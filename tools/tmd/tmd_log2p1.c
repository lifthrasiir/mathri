/* Audit of the TMD axioms of the correctly rounded binary64 log2p1 (Mathri/Log2p1/F64/CR/TMD.lean)
   and of its interval version (Mathri/Log2p1/F64/IN/TMD.lean) against the hard-to-round cases
   published by CORE-MATH (src/binary64/log2p1/log2p1.wc, https://gitlab.inria.fr/core-math/core-math).

   Unlike log2, log2p1(x0·2^e) is no function of log2p1(x0) and e, so every listed input is checked
   as it is, and its neighbours. For each x it computes y = log2p1(x) with MPFR at 400 bits and the
   distance d from y to the nearest rounding boundary of round-to-nearest (a midpoint between
   consecutive binary64 numbers, subnormals included), relative to |y|. It prints the smallest d,
   a histogram of -log2 d, and exits with 0 iff d > 2^-118 for every input.
   The exact cases are skipped: y is an integer at x = 2^n - 1.

   Besides the list (each input and its two neighbours) it checks the 2^17 inputs on each side of 0,
   of -1/2 and of ±2^-1022, and the 2^13 on each side of every 2^n - 1 for n in [-53, 54].

   Result (CORE-MATH's list, 6,509,888 inputs in all): the closest is -0x1.005fba61a5614p-85, at
   2^-114.60·|log2p1 x|; with `in`, 0x1.bde76c2db52fbp+91, at 2^-112.37·|log2p1 x|. About 100 s.

   With `in` first it audits the strict axiom of mathri_log2p1_in instead: d is the distance to the
   nearest binary64, not to the nearest midpoint.

     cc -O2 -o tmd_log2p1 tools/tmd/tmd_log2p1.c -lmpfr -lgmp
     ./tmd_log2p1 [in] core-math/src/binary64/log2p1/log2p1.wc     # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <mpfr.h>

static int in_mode, bits;
enum { BITS_IN = 118, BITS = 118 };

static mpfr_t X, Y, F, T;
static long n, bad;
static double worst, worstx;
static long hist[200];

static int exact(double x) {
  /* 1 + x a power of two */
  double s = 1.0 + x;
  if (s - 1.0 != x) return 0; /* 1 + x not a binary64: no power of two either */
  int e;
  return frexp(s, &e) == 0.5;
}

static void check(double x) {
  if (!(x > -1) || !isfinite(x) || x == 0) return;
  if (exact(x)) return;
  n++;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_log2p1(Y, X, MPFR_RNDN);
  long E = mpfr_get_exp(Y) - 1; /* 2^E <= |y| < 2^(E+1) */
  if (E < -1022) E = -1022;     /* subnormal results: ulp 2^-1074 */
  mpfr_abs(F, Y, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  if (in_mode) {
    mpfr_ui_sub(T, 1, F, MPFR_RNDN);
    mpfr_min(T, T, F, MPFR_RNDN);
  } else {
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
  }
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, Y, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN);
  double t = 999;
  if (!mpfr_zero_p(T)) { mpfr_log2(T, T, MPFR_RNDN); t = -mpfr_get_d(T, MPFR_RNDN); }
  if (t > worst) { worst = t; worstx = x; }
  int b = t < 199 ? (int)t : 199;
  hist[b]++;
  if (t >= bits) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", bits, x, t); }
}

static void around(double c, int k) {
  double lo = c, hi = c;
  check(c);
  for (int i = 0; i < k; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    check(lo); check(hi);
  }
}

int main(int argc, char **argv) {
  in_mode = argc == 3 && strcmp(argv[1], "in") == 0;
  if (argc != 2 + in_mode) { fprintf(stderr, "usage: %s [in] log2p1.wc\n", argv[0]); return 2; }
  argv += in_mode;
  bits = in_mode ? BITS_IN : BITS;
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_init2(X, 53);
  mpfr_inits2(400, Y, F, T, (mpfr_ptr)0);
  time_t t0 = time(0), tl = t0;
  long lines = 0;
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    around(x, 1);
    if (++lines % 65536 == 0 && time(0) - tl >= 30) {
      tl = time(0);
      fprintf(stderr, "list: %ld lines  %ld s\n", lines, (long)(tl - t0));
    }
  }
  fprintf(stderr, "list done: %ld lines  %ld s\n", lines, (long)(time(0) - t0));
  int K = getenv("TMD_NOEXTRA") ? 0 : 1 << 17;
  around(0.0, K);
  around(-0.5, K);
  around(0x1p-1022, K);
  around(-0x1p-1022, K);
  for (int k = -53; k <= 54; k++) around(ldexp(1, k) - 1, K >> 4);
  fprintf(stderr, "all done  %ld s\n", (long)(time(0) - t0));
  printf("log2p1%s: %ld inputs\n", in_mode ? " in" : "", n);
  for (int b = 0; b < 200; b++)
    if (hist[b] && b >= 100) printf("  2^-%d..: %ld\n", b, hist[b]);
  printf("closest: %a, 2^-%.3f·|log2p1 x|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|log2p1 x|\n", bad ? "FAIL" : "OK", bits);
  return bad != 0;
}
