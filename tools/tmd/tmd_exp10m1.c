/* Audit of the TMD axiom of the correctly rounded binary64 exp10m1
   (Mathri/Exp10m1/F64/CR/TMD.lean) against the hard-to-round cases published by CORE-MATH
   (src/binary64/exp10m1/exp10m1.wc, https://gitlab.inria.fr/core-math/core-math), whose inputs
   cover both signs and every binade down to the subnormals.

   For every nonzero input x with -0x1.041704c068efp+4 < x and 10^x - 1 < 2^1024 it computes
   10^x - 1 with MPFR at 400 bits and the distance d(x) from it to the nearest rounding boundary of
   round-to-nearest (a midpoint between consecutive binary64 numbers, on the subnormal grid below
   2^-1022), relative to |10^x - 1|. It prints the smallest d(x) and exits with 0 iff
   d(x) > 2^-118 for every input. At the integers 1 ... 15, 10^x - 1 is a binary64 number, half an
   ulp from the midpoints; at x = 16 it is a midpoint itself (10^16 - 1 is odd and has 54 bits),
   which the axiom leaves out and the tool skips.

   Besides the listed inputs (each with both signs) it checks the integers -308 ... 308, and the
   2^20 inputs on each side of: 0 (the subnormal inputs), the lower end (where 10^x - 1 crosses the
   midpoint -1 + 2^-54), 16 and the upper end 0x1.34413509f79ffp+8.

   The inputs are split over threads (THREADS, default 2); progress goes to stderr.

   With `in` first, it audits the strict axiom of `mathri_exp10m1_in`
   (Mathri/Exp10m1/F64/IN/TMD.lean) instead: the distance from 10^x - 1 to the nearest binary64
   number, relative to |10^x - 1|, must be more than 2^-118 for every input but the integers
   1 ... 15 (where 10^x - 1 is a binary64; x = 16 is checked as any other input) and the inputs
   the axiom lists apart (exp10m1InHard), which are checked to lie strictly between the two
   adjacent binary64 numbers listed. Besides the inputs above it checks the 2^16 inputs on each
   side of each integer 1 ... 16 and the 2^20 inputs on each side of -53·log10 2 (where 10^x - 1
   crosses -1 + 2^-53). An input within 2^-118 is printed with its brackets, as a line of the list.

     cc -O2 -o tmd_exp10m1 tools/tmd/tmd_exp10m1.c -lmpfr -lgmp -lpthread
     ./tmd_exp10m1 core-math/src/binary64/exp10m1/exp10m1.wc     # prints OK and exits with 0
     ./tmd_exp10m1 in core-math/src/binary64/exp10m1/exp10m1.wc  # the strict axiom of exp10m1_in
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
static const double LOEND = -0x1.041704c068efp+4, HIEND = 0x1.34413509f79ffp+8;

static double *xs;
static long nx, cap;
static struct timespec t0;
static long ndone;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static long n, bad;
static double worst, worstx;
static int inmode;

/* The inputs the axiom of exp10m1_in lists apart: the words of x, of the binary64 below
   10^x - 1 and of the one above (exp10m1InHard). */
static const uint64_t hard[][3] = {
  {0x3ff75f49c6ad3badULL, 0x403be41d8fa665f9ULL, 0x403be41d8fa665faULL},
  {0xbfe1416c72a588a6ULL, 0xbfe6c13e386e97b1ULL, 0xbfe6c13e386e97b0ULL},
};
enum { NHARD = sizeof hard / sizeof hard[0] };

static int is_hard(double x) {
  uint64_t w;
  memcpy(&w, &x, 8);
  for (int i = 0; i < NHARD; i++)
    if (w == hard[i][0]) return 1;
  return 0;
}

static void add(double x) {
  if (!isfinite(x) || x == 0 || x <= LOEND || x > HIEND) return;
  if (inmode ? (x >= 1 && x <= 15 && x == floor(x)) || is_hard(x) : x == 16) return;
  if (nx == cap) { cap = cap ? 2 * cap : 1 << 20; xs = realloc(xs, cap * sizeof *xs); }
  xs[nx++] = x;
}

static void aroundN(double c, int n) {
  double lo = c, hi = c;
  add(c);
  for (int i = 0; i < n; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    add(lo); add(hi);
  }
}

static void around(double c) { aroundN(c, 1 << 20); }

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
      mpfr_exp10m1(S, X, MPFR_RNDN);
      mpfr_abs(S, S, MPFR_RNDN);
      if (mpfr_cmp_ui_2exp(S, 1, 1024) >= 0) continue;
      myn++;
      long E = mpfr_get_exp(S) - 1;
      if (E < -1022) E = -1022;
      mpfr_mul_2si(F, S, 52 - E, MPFR_RNDN);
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
      double t = -log2(mpfr_get_d(T, MPFR_RNDN));
      if (t > myworst) { myworst = t; myworstx = x; }
      if (t >= BITS) {
        mybad++;
        if (inmode) {
          mpfr_exp10m1(T, X, MPFR_RNDN);
          double d = mpfr_get_d(T, MPFR_RNDD), u = mpfr_get_d(T, MPFR_RNDU);
          uint64_t wx, wd, wu;
          memcpy(&wx, &x, 8); memcpy(&wd, &d, 8); memcpy(&wu, &u, 8);
          pthread_mutex_lock(&mu);
          printf("within 2^-%d: %a (2^-%.3f)  {0x%016llx, 0x%016llx, 0x%016llx},\n", BITS, x, t,
                 (unsigned long long)wx, (unsigned long long)wd, (unsigned long long)wu);
          pthread_mutex_unlock(&mu);
        } else
          printf("within 2^-%d: %a (2^-%.3f)\n", BITS, x, t);
      }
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
  if (argc != 2) { fprintf(stderr, "usage: %s [in] exp10m1.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  clock_gettime(CLOCK_MONOTONIC, &t0);
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    add(x); add(-x);
  }
  for (int k = 1; k <= 308; k++) { add(k); add(-k); }
  around(0);
  around(LOEND);
  around(16);
  around(HIEND);
  if (inmode) {
    for (int k = 1; k <= 16; k++) aroundN(k, 1 << 16);
    around(-53 * 0x1.34413509f79ffp-2);
  }
  /* checks of the claims in the header */
  {
    mpfr_t S; mpfr_init2(S, 400);
    for (int k = 1; k <= 16; k++) {
      mpfr_ui_pow_ui(S, 10, k, MPFR_RNDN); mpfr_sub_ui(S, S, 1, MPFR_RNDN);
      int fits = mpfr_min_prec(S) <= 53;
      if (fits != (k <= 15)) { printf("integer %d: 10^x - 1 %s a binary64\n", k, fits ? "is" : "is not"); bad++; }
    }
    if (mpfr_min_prec(S) != 54) { printf("10^16 - 1 is not a midpoint\n"); bad++; }
    mpfr_clear(S);
  }
  int nt = getenv("THREADS") ? atoi(getenv("THREADS")) : 2;
  pthread_t th[64];
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, work, 0);
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  if (inmode) {
    mpfr_t X, S, A, B;
    mpfr_init2(X, 53);
    mpfr_inits2(400, S, A, B, (mpfr_ptr)0);
    for (int i = 0; i < NHARD; i++) {
      double x, d, u;
      memcpy(&x, &hard[i][0], 8); memcpy(&d, &hard[i][1], 8); memcpy(&u, &hard[i][2], 8);
      mpfr_set_d(X, x, MPFR_RNDN);
      mpfr_exp10m1(S, X, MPFR_RNDN);
      mpfr_set_d(A, d, MPFR_RNDN); mpfr_set_d(B, u, MPFR_RNDN);
      int adj = d > 0 ? hard[i][2] == hard[i][1] + 1 : hard[i][1] == hard[i][2] + 1;
      if (!(adj && mpfr_cmp(A, S) < 0 && mpfr_cmp(S, B) < 0)) {
        bad++;
        printf("listed %a: 10^x - 1 not strictly between %a and %a\n", x, d, u);
      }
    }
    printf("listed: %d inputs, each strictly between its two adjacent binary64 numbers\n", NHARD);
    /* the integers 1 ... 15: 10^x - 1 is a binary64 */
    mpfr_t E; mpfr_init2(E, 400);
    for (int k = 1; k <= 15; k++) {
      mpfr_set_d(X, k, MPFR_RNDN);
      mpfr_exp10m1(E, X, MPFR_RNDN);
      if (mpfr_cmp_d(E, mpfr_get_d(E, MPFR_RNDN)) != 0) { printf("10^%d - 1 is no binary64\n", k); bad++; }
    }
    mpfr_clear(E);
    mpfr_clears(X, S, A, B, (mpfr_ptr)0);
  }
  printf("exp10m1%s: %ld inputs\n", inmode ? " (in)" : "", n);
  printf("closest: %a, 2^-%.3f·|10^x - 1|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|10^x - 1|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
