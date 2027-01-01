/* Audit of the TMD axiom of the correctly rounded binary64 exp2m1 (Mathri/Exp2m1/F64/CR/TMD.lean)
   against the hard-to-round cases published by CORE-MATH (src/binary64/exp2m1/exp2m1.wc,
   https://gitlab.inria.fr/core-math/core-math): (1) the worst cases whose result is subnormal,
   (2) the "generic" worst cases on [2^-1022, 2^-1021), which CORE-MATH checked to be, scaled by
   powers of two, those of every binade up to 2^-106, (3) random inputs, (4) BaCSeL's worst cases
   for -54 <= x <= 1024, |x| >= 2^-106 (at least 43 identical bits after the round bit).

   For every input x, x != 0, -54 < x < 1024 and x != 54, it computes 2^x - 1 with MPFR and the
   distance d(x) from it to the nearest midpoint between consecutive binary64 numbers (subnormal
   ones included), relative to |2^x - 1|. It prints the smallest d(x) and exits with 0 iff
   d(x) > 2^-118 for every input. At x = 54, 2^54 - 1 is itself a midpoint (the axiom leaves it
   out; the program returns 2^54, its rounding to even), and at the integers from -53 to 53,
   2^x - 1 is a binary64.

   Inputs: every listed input with both signs (the list is symmetric), the inputs of (2) scaled
   by 2^k into every binade from [2^-1022, 2^-1021) to [2^-107, 2^-106), with both signs, and the
   2^18 inputs on each side of: +-2^-1021, +-2^-128, +-2^-106, +-2^-53, +-1/16, -54, 1024, 709,
   and the integers from -53 to 54. Each input is first evaluated at 128 bits, and again at 400
   bits when the first evaluation puts it within 2^-110 of a midpoint. The inputs are split over
   threads (THREADS, default 2); progress goes to stderr.

     cc -O2 -o tmd_exp2m1 tools/tmd/tmd_exp2m1.c -lmpfr -lgmp -lpthread
     ./tmd_exp2m1 core-math/src/binary64/exp2m1/exp2m1.wc     # prints OK and exits with 0

   With `in` first, it audits the strict axiom of `mathri_exp2m1_in`
   (Mathri/Exp2m1/F64/IN/TMD.lean) instead, on the same inputs: the distance from 2^x - 1 to the
   nearest binary64 number (subnormal ones included), relative to |2^x - 1|, must be more than
   2^-118. The integers are left out: 2^n - 1 is a binary64 for -53 <= n <= 53, and lies strictly
   between 2^n - 2^(n-53) and 2^n for 54 <= n <= 1023, within 2^-n·|2^n - 1| of 2^n (the program
   and its proof handle them apart). CORE-MATH's lists hold the hard cases of every rounding mode
   (identical bits after the round bit, whichever its value); the words around the integers and
   around +-23/256 are added.

     ./tmd_exp2m1 in core-math/src/binary64/exp2m1/exp2m1.wc  # the strict axiom of exp2m1_in
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>
#include <pthread.h>
#include <time.h>

enum { BITS = 118 };
static int inmode;

static double *xs;
static long nx, cap;
static long n, bad, nslow;
static double worst, worstx;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static struct timespec t0;
static long ndone, next;

static void add(double x) {
  if (!isfinite(x) || x == 0 || x <= -54 || x >= 1024) return;
  if (inmode ? x == rint(x) : x == 54) return;
  if (nx == cap) { cap = cap ? 2 * cap : 1 << 20; xs = realloc(xs, cap * sizeof *xs); }
  xs[nx++] = x;
}

/* -log2 of the distance from S = 2^x - 1 to the nearest midpoint (cr) or binary64 (in), relative
   to |S|, computed at the precision of S. */
static double dist(mpfr_t X, mpfr_t S, mpfr_t F, mpfr_t T) {
  mpfr_exp2m1(S, X, MPFR_RNDN);
  long E = mpfr_get_exp(S) - 1;     /* 2^E <= |S| < 2^(E+1) */
  if (E < -1022) E = -1022;         /* the subnormal grid: spacing 2^-1074 */
  mpfr_abs(F, S, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  if (inmode) {
    mpfr_ui_sub(T, 1, F, MPFR_RNDN);
    if (mpfr_cmp(T, F) > 0) mpfr_set(T, F, MPFR_RNDN);
  } else {
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
  }
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, S, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN);
  if (mpfr_zero_p(T)) return 1e9;
  mpfr_log2(T, T, MPFR_RNDN);
  return -mpfr_get_d(T, MPFR_RNDN);
}

enum { CH = 4096 };

static void *work(void *arg) {
  (void)arg;
  mpfr_t X, S, F, T, S2, F2, T2;
  mpfr_init2(X, 53);
  mpfr_inits2(128, S, F, T, (mpfr_ptr)0);
  mpfr_inits2(400, S2, F2, T2, (mpfr_ptr)0);
  long myn = 0, mybad = 0, myslow = 0;
  double myworst = 0, myworstx = 0;
  for (;;) {
    long lo = __atomic_fetch_add(&next, CH, __ATOMIC_RELAXED);
    if (lo >= nx) break;
    long hi = lo + CH < nx ? lo + CH : nx;
    for (long i = lo; i < hi; i++) {
      double x = xs[i];
      mpfr_set_d(X, x, MPFR_RNDN);
      double t = dist(X, S, F, T);
      myn++;
      if (t >= 110) { myslow++; t = dist(X, S2, F2, T2); }
      if (t > myworst) { myworst = t; myworstx = x; }
      if (t >= BITS) { mybad++; printf("within 2^-%d: %a (2^-%.3f)\n", BITS, x, t); }
    }
    long d = __atomic_add_fetch(&ndone, hi - lo, __ATOMIC_RELAXED);
    if ((d - (hi - lo)) * 64 / nx != d * 64 / nx) {
      struct timespec t1;
      clock_gettime(CLOCK_MONOTONIC, &t1);
      fprintf(stderr, "done %ld/64  %.0f s\n", d * 64 / nx,
              (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec));
    }
  }
  pthread_mutex_lock(&mu);
  n += myn; bad += mybad; nslow += myslow;
  if (myworst > worst) { worst = myworst; worstx = myworstx; }
  pthread_mutex_unlock(&mu);
  mpfr_clears(X, S, F, T, S2, F2, T2, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}

static void around(double c) {
  double lo = c, hi = c;
  add(c);
  for (int i = 0; i < 1 << 18; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    add(lo); add(hi);
  }
}

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "in")) { inmode = 1; argv++; argc--; }
  if (argc != 2) { fprintf(stderr, "usage: %s [in] exp2m1.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    add(x); add(-x);
    double a = fabs(x);
    if (a >= 0x1p-1022 && a < 0x1p-1021)
      for (int k = 1; k <= 915; k++) { add(ldexp(x, k)); add(-ldexp(x, k)); }
  }
  double c[] = {0x1p-1021, 0x1p-128, 0x1p-106, 0x1p-53, 0x1p-4, 1024, 709};
  for (int i = 0; i < 7; i++) { around(c[i]); around(-c[i]); }
  for (int i = -54; i <= 54; i++) around(i);
  if (inmode) { around(0x1.7p-4); around(-0x1.7p-4); }
  fprintf(stderr, "%ld inputs\n", nx);
  clock_gettime(CLOCK_MONOTONIC, &t0);
  int nt = getenv("THREADS") ? atoi(getenv("THREADS")) : 2;
  pthread_t th[64];
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, work, 0);
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  printf("exp2m1%s: %ld inputs, %ld at 400 bits\n", inmode ? " (in)" : "", n, nslow);
  printf("closest: %a, 2^-%.3f·|2^x - 1|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|2^x - 1| from a %s\n", bad ? "FAIL" : "OK", BITS,
         inmode ? "binary64" : "midpoint");
  return bad != 0;
}
