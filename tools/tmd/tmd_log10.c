/* Audit of the TMD axiom of the correctly rounded binary64 log (Mathri/Log/F64/CR/TMD.lean) against
   the hard-to-round cases published by CORE-MATH (src/binary64/log/log.wc,
   https://gitlab.inria.fr/core-math/core-math).

   The file lists inputs x. For each listed positive finite x it computes y = log x with MPFR (at 500
   bits) and the distance d from y to the nearest rounding boundary of round-to-nearest (a midpoint
   between consecutive binary64 numbers), relative to |y|. It prints the smallest d and exits with 0
   iff d > 2^-BITS for every input. x = 1 is skipped: log x = 0 there, a binary64 number.

   Besides the list it checks the 2^20 inputs on each side of 1, where log x is x - 1 up to a
   relative 2^-53, and the 2^20 inputs on each side of 2^-1022 (the subnormals, scaled by the
   program before its kernel).

   With `in` first (./tmd_log in log.wc) it audits the strict axiom of mathri_log_in instead
   (Mathri/Log/F64/IN/TMD.lean): d is the distance to the nearest binary64, not to the nearest
   midpoint, against the same bound.

     cc -O2 -o tmd_log tools/tmd/tmd_log.c -lmpfr -lgmp
     ./tmd_log [in] core-math/src/binary64/log/log.wc     # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

static int in_mode, bits;
enum { BITS_IN = 119, BITS = 119 };

static mpfr_t X, Y, F, T;
static long n, bad;
static double worst, worstx, worstn, worstnx;
/* the one exception of each axiom: the cr axiom states RN(log10 x) there, the in axiom log10 x's
   neighbours (checked below) */
static const double HARD = 0x1.e12d66744ff81p+429, HARD_IN = 0x1.ce41d8fa665fap+4;

/* x = 10^k, 0 <= k <= 22: log10 x = k exactly */
static int is_pow10(double x) {
  double p = 1;
  for (int k = 0; k <= 22; k++, p *= 10)
    if (x == p) return 1;
  return 0;
}

static void check(double x) {
  if (!(x > 0) || !isfinite(x) || is_pow10(x)) return;
  n++;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_log10(Y, X, MPFR_RNDN);
  /* |y| = (N + g)·2^(E-52), 2^E <= |y| < 2^(E+1), g in [0, 1) (|y| >= 2^-54: no subnormal result) */
  long E = mpfr_get_exp(Y) - 1;
  mpfr_abs(F, Y, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  if (in_mode) { /* distance to the nearest binary64, in ulps */
    mpfr_ui_sub(T, 1, F, MPFR_RNDN);
    mpfr_min(T, T, F, MPFR_RNDN);
  } else {
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN); /* distance to the midpoint, in ulps */
  }
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, Y, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* relative */
  double t = -log2(mpfr_get_d(T, MPFR_RNDN));
  if (x == (in_mode ? HARD_IN : HARD)) { printf("exception %a: 2^-%.3f\n", x, t); return; }
  if (t > worstn) { worst = worstn; worstx = worstnx; worstn = t; worstnx = x; }
  else if (t > worst) { worst = t; worstx = x; }
  if (t >= bits) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", bits, x, t); }
}

static void around(double c) {
  double lo = c, hi = c;
  check(c);
  for (int i = 0; i < 1 << 20; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    check(lo); check(hi);
  }
}

int main(int argc, char **argv) {
  in_mode = argc == 3 && strcmp(argv[1], "in") == 0;
  if (argc != 2 + in_mode) { fprintf(stderr, "usage: %s [in] log.wc\n", argv[0]); return 2; }
  argv += in_mode;
  bits = in_mode ? BITS_IN : BITS;
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_init2(X, 53);
  mpfr_inits2(500, Y, F, T, (mpfr_ptr)0);
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    check(x);
  }
  around(1.0);
  around(0x1p-1022);
  printf("log10: %ld inputs\n", n);
  printf("closest: %a, 2^-%.3f·|log10 x|\n", worstnx, worstn);
  printf("second: %a, 2^-%.3f·|log10 x|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|log10 x|\n", bad ? "FAIL" : "OK", bits);
  return bad != 0;
}
