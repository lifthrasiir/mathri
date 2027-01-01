/* Audit of the TMD axiom of the correctly rounded binary64 exp10 (Mathri/Exp10/F64/CR/TMD.lean)
   against the hard-to-round cases published by CORE-MATH (src/binary64/exp10/exp10.wc,
   https://gitlab.inria.fr/core-math/core-math), from Lefèvre's and BaCSeL's searches over every
   binade of the result, the subnormal ones included.

   For every input x with -1075·log10 2 < x < 1024·log10 2 and |x| >= 2^-56 it computes 10^x with
   MPFR at 400 bits and the distance d(x) from 10^x to the nearest rounding boundary of
   round-to-nearest (a midpoint between consecutive binary64 numbers, on the subnormal grid below
   2^-1022), relative to 10^x. It prints the smallest d(x) and exits with 0 iff d(x) > 2^-118 for
   every input. The ends are tested on 10^x itself: the input is in the range iff
   2^-1075 < 10^x < 2^1024. The exact cases 10^n (0 < n <= 22) are binary64 numbers, half an ulp
   from the midpoints; 10^23 is a midpoint (5^23 has 54 bits), which the axiom leaves out and the
   tool skips.

   Besides the listed inputs the tool checks the 2^20 inputs on each side of the two crossings of
   tiny inputs, where 10^x passes the midpoints 1 - 2^-54 (x about -2^-54/log 10) and 1 + 2^-53
   (x about 2^-53/log 10), and of the two ends of the range.

   With `in` first, it audits the strict axiom of `mathri_exp10_in` (Mathri/Exp10/F64/IN/TMD.lean)
   instead: for -1074·log10 2 <= x < 1024·log10 2 and |x| >= 2^-56 the distance from 10^x to the
   nearest binary64 number (on the subnormal grid below 2^-1022), relative to 10^x, and must be
   more than 2^-118. The exact cases 10^n (0 < n <= 22) are left out, 10^23 is kept; the crossings
   are those of 10^x with 1 + 2^-52 and 1 - 2^-53, and the lower end is -1074·log10 2. The three
   inputs the axiom lists apart (exp10InHard: 0x1.d7d271ab4eeb4p-2 and the inputs 1 above and
   below, at 2^-118.45·10^x) are left out of the distance and checked to lie strictly between the
   binary64 c listed and the next one.

   The inputs are split over threads (THREADS, default 2); progress goes to stderr.

     cc -O2 -o tmd_exp10 tools/tmd/tmd_exp10.c -lmpfr -lgmp -lpthread
     ./tmd_exp10 core-math/src/binary64/exp10/exp10.wc     # prints OK and exits with 0
     ./tmd_exp10 in core-math/src/binary64/exp10/exp10.wc  # the strict axiom of exp10_in
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <mpfr.h>
#include <pthread.h>

enum { BITS = 118 };
static int inmode;
/* exp10InHard (Mathri/Exp10/F64/IN/TMD.lean): x and the binary64 c below 10^x */
static const double hardx[3] = {0x1.d7d271ab4eeb4p-2, 0x1.75f49c6ad3badp+0, -0x1.1416c72a588a6p-1};
static const double hardc[3] = {0x1.71ce472eb84c7p+1, 0x1.ce41d8fa665f9p+4, 0x1.27d838f22d09fp-2};

static double *xs;
static long nx, cap;
static struct timespec t0;
static long ndone;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static long n, bad;
static double worst, worstx;

static void add(double x) {
  if (!isfinite(x) || fabs(x) < 0x1p-56 || fabs(x) > 330) return;
  if (inmode ? (x >= 1 && x <= 22 && x == (int)x) : x == 23) return;
  if (inmode)
    for (int i = 0; i < 3; i++)
      if (x == hardx[i]) return;
  if (nx == cap) { cap = cap ? 2 * cap : 1 << 20; xs = realloc(xs, cap * sizeof *xs); }
  xs[nx++] = x;
}

static void around(double c) {
  double lo = c, hi = c;
  add(c);
  for (int i = 0; i < 1 << 20; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    add(lo); add(hi);
  }
}

enum { CH = 4096 };
static long next;

static void *work(void *arg) {
  (void)arg;
  mpfr_t X, S, F, T;
  mpfr_init2(X, 53);
  mpfr_inits2(400, S, F, T, (mpfr_ptr)0);
  long myn = 0, mybad = 0;
  double myworst = 0, myworstx = 0;
  for (;;) {
    long lo = __atomic_fetch_add(&next, CH, __ATOMIC_RELAXED);
    if (lo >= nx) break;
    long hi = lo + CH < nx ? lo + CH : nx;
    for (long i = lo; i < hi; i++) {
      double x = xs[i];
      mpfr_set_d(X, x, MPFR_RNDN);
      mpfr_exp10(S, X, MPFR_RNDN);
      if (mpfr_cmp_ui_2exp(S, 1, 1024) >= 0) continue;
      if (inmode ? mpfr_cmp_ui_2exp(S, 1, -1074) < 0 : mpfr_cmp_ui_2exp(S, 1, -1075) <= 0) continue;
      myn++;
      long E = mpfr_get_exp(S) - 1;
      if (E < -1022) E = -1022;
      mpfr_mul_2si(F, S, 52 - E, MPFR_RNDN);
      mpfr_frac(F, F, MPFR_RNDN);
      if (inmode) {
        /* the distance to the nearest integer: min(f, 1 - f) */
        mpfr_ui_sub(T, 1, F, MPFR_RNDN);
        if (mpfr_cmp(T, F) > 0) mpfr_set(T, F, MPFR_RNDN);
      } else {
        mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
        mpfr_abs(T, T, MPFR_RNDN);
      }
      mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
      mpfr_div(T, T, S, MPFR_RNDN);
      double t = -log2(mpfr_get_d(T, MPFR_RNDN));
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
  n += myn; bad += mybad;
  if (myworst > worst) { worst = myworst; worstx = myworstx; }
  pthread_mutex_unlock(&mu);
  mpfr_clears(X, S, F, T, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "in")) { inmode = 1; argv++; argc--; }
  if (argc != 2) { fprintf(stderr, "usage: %s [in] exp10.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  clock_gettime(CLOCK_MONOTONIC, &t0);
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    add(x);
  }
  for (int k = 1; k <= 23; k++) add(k);
  if (inmode) {
    around(-0x1p-53 / M_LN10);
    around(0x1p-52 / M_LN10);
    around(0x1.34413509f79ffp+8);
    around(-1074 * 0x1.34413509f79ffp-2); /* -1074·log10 2, to within a few ulps */
  } else {
    around(-0x1p-54 / M_LN10);
    around(0x1p-53 / M_LN10);
    around(0x1.34413509f79ffp+8);
    around(-0x1.439b746e36b52p+8);
  }
  int nt = getenv("THREADS") ? atoi(getenv("THREADS")) : 2;
  pthread_t th[64];
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, work, 0);
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  if (inmode) {
    mpfr_t X, S;
    mpfr_init2(X, 53);
    mpfr_init2(S, 400);
    for (int i = 0; i < 3; i++) {
      mpfr_set_d(X, hardx[i], MPFR_RNDN);
      mpfr_exp10(S, X, MPFR_RNDN);
      int ok = mpfr_cmp_d(S, hardc[i]) > 0 && mpfr_cmp_d(S, nextafter(hardc[i], INFINITY)) < 0;
      printf("listed %a: 10^x in (%a, next) %s\n", hardx[i], hardc[i], ok ? "yes" : "NO");
      if (!ok) bad++;
    }
    mpfr_clears(X, S, (mpfr_ptr)0);
  }
  printf("exp10%s: %ld inputs\n", inmode ? " (in)" : "", n);
  printf("closest: %a, 2^-%.3f·10^x\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·10^x\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
