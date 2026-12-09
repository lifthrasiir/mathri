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

     cc -O2 -o tmd_log tools/tmd_log.c -lmpfr -lgmp
     ./tmd_log core-math/src/binary64/log/log.wc     # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

enum { BITS = 119 };

static mpfr_t X, Y, F, T;
static long n, bad;
static double worst, worstx;

static void check(double x) {
  if (!(x > 0) || !isfinite(x) || x == 1) return;
  n++;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_log(Y, X, MPFR_RNDN);
  /* |y| = (N + g)·2^(E-52), 2^E <= |y| < 2^(E+1), g in [0, 1) (|y| >= 2^-54: no subnormal result) */
  long E = mpfr_get_exp(Y) - 1;
  mpfr_abs(F, Y, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* distance to the midpoint, in ulps */
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, Y, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* relative */
  double t = -log2(mpfr_get_d(T, MPFR_RNDN));
  if (t > worst) { worst = t; worstx = x; }
  if (t >= BITS) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", BITS, x, t); }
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
  if (argc != 2) { fprintf(stderr, "usage: %s log.wc\n", argv[0]); return 2; }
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
  printf("log: %ld inputs\n", n);
  printf("closest: %a, 2^-%.3f·|log x|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|log x|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
