/* Audit of the TMD axioms of the correctly rounded binary64 atan, asin and acos
   (Mathri/Atan/F64/CR/TMD.lean) against the hard-to-round cases published by CORE-MATH
   (src/binary64/atan/atan.wc, asin/asin.wc and acos/acos.wc,
   https://gitlab.inria.fr/core-math/core-math).

   The files list inputs x. For each listed x, both signs, it computes y = f(x) with MPFR at 420 bits
   and the distance d from y to the nearest rounding boundary of round-to-nearest (a midpoint between
   consecutive binary64 numbers), relative to |y|. It prints the smallest d and exits with 0 iff
   d > 2^-BITS for every input, BITS = 122 for atan and 117 for asin and acos. The inputs where y is
   0 (atan 0, asin 0, acos 1) are skipped: y is a binary64 number there.

   Besides the list it checks the 2^20 inputs on each side of the ends of the program's branches:
   1, 2^-27 and 2^54 for atan; 1, 1/2, 1/√2, 2^-26 and 2^-55 for asin and acos, both signs.

     cc -O2 -o tmd_atan64 tools/tmd_atan64.c -lmpfr -lgmp
     ./tmd_atan64 atan core-math/src/binary64/atan/atan.wc     # prints OK and exits with 0
     ./tmd_atan64 asin core-math/src/binary64/asin/asin.wc
     ./tmd_atan64 acos core-math/src/binary64/acos/acos.wc
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

static int fn, BITS;
static mpfr_t X, Y, F, T;
static long n, bad;
static double worst, worstx;

static void check(double x) {
  if (!isfinite(x) || (fn > 0 && fabs(x) > 1)) return;
  mpfr_set_d(X, x, MPFR_RNDN);
  if (fn == 0) mpfr_atan(Y, X, MPFR_RNDN);
  else if (fn == 1) mpfr_asin(Y, X, MPFR_RNDN);
  else mpfr_acos(Y, X, MPFR_RNDN);
  if (mpfr_zero_p(Y)) return;
  n++;
  /* |y| = (N + g)·2^(E-52), 2^E <= |y| < 2^(E+1), g in [0, 1) */
  long E = mpfr_get_exp(Y) - 1;
  if (E < -1022) E = -1022;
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
  for (int s = 0; s < 2; s++) {
    double lo = s ? -c : c, hi = lo;
    check(lo);
    for (int i = 0; i < 1 << 20; i++) {
      lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
      check(lo); check(hi);
    }
  }
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: %s atan|asin|acos FILE.wc\n", argv[0]); return 2; }
  if (!strcmp(argv[1], "atan")) { fn = 0; BITS = 122; }
  else if (!strcmp(argv[1], "asin")) { fn = 1; BITS = 117; }
  else if (!strcmp(argv[1], "acos")) { fn = 2; BITS = 117; }
  else { fprintf(stderr, "unknown function %s\n", argv[1]); return 2; }
  FILE *in = fopen(argv[2], "r");
  if (!in) { perror(argv[2]); return 2; }
  mpfr_init2(X, 53);
  mpfr_inits2(420, Y, F, T, (mpfr_ptr)0);
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    check(x);
    check(-x);
  }
  if (fn == 0) { around(1.0); around(0x1p-27); around(0x1p54); }
  else { around(1.0); around(0.5); around(0x1.6a09e667f3bcdp-1); around(0x1p-26); around(0x1p-55); }
  printf("%s: %ld inputs\n", argv[1], n);
  printf("closest: %a, 2^-%.3f·|f(x)|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|f(x)|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
