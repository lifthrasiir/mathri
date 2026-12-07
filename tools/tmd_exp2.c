/* Audit of the TMD axiom of the correctly rounded binary64 exp2 (Mathri/Exp2/F64/CR/TMD.lean)
   against the hard-to-round cases published by CORE-MATH (src/binary64/exp2/exp2.wc,
   https://gitlab.inria.fr/core-math/core-math).

   For every input x with -1075 < x < 1024 and |x| >= 2^-56 it computes 2^x with MPFR at 400 bits
   and the distance d(x) from 2^x to the nearest rounding boundary of round-to-nearest (a midpoint
   between consecutive binary64 numbers, on the subnormal grid below 2^-1022), relative to 2^x. It
   prints the smallest d(x) and exits with 0 iff d(x) > 2^-118 for every input. Integers x are
   skipped: 2^x is a binary64 number there.

   The file lists inputs of both signs. Besides them the tool checks the 2^20 inputs on each side
   of the two crossings of tiny inputs, where 2^x passes the midpoints 1 - 2^-54 (x about
   -2^-54/log 2) and 1 + 2^-53 (x about 2^-53/log 2): there 2^x is 1 + x·log 2 up to 2^-106, and
   consecutive inputs move it by about 2^-106, so these are the inputs nearest to the midpoints.

     cc -O2 -o tmd_exp2 tools/tmd_exp2.c -lmpfr -lgmp
     ./tmd_exp2 core-math/src/binary64/exp2/exp2.wc     # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

enum { BITS = 118 };

static mpfr_t X, S, F, T;
static long n, bad;
static double worst, worstx;

static void check(double x) {
  if (!isfinite(x) || x <= -1075 || x >= 1024 || fabs(x) < 0x1p-56) return;
  if (floor(x) == x) return;
  n++;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_ui_pow(S, 2, X, MPFR_RNDN);
  /* 2^x = (N + g)·2^(E-52), 2^E <= 2^x < 2^(E+1) (E >= -1022), g in [0, 1) */
  long E = mpfr_get_exp(S) - 1;
  if (E < -1022) E = -1022;
  mpfr_mul_2si(F, S, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* distance to the midpoint, in ulps */
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, S, MPFR_RNDN); /* relative */
  double t = -log2(mpfr_get_d(T, MPFR_RNDN));
  if (t > worst) { worst = t; worstx = x; }
  if (t >= BITS) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", BITS, x, t); }
}

/* The 2^20 inputs on each side of the input nearest to c. */
static void around(double c) {
  double lo = c, hi = c;
  check(c);
  for (int i = 0; i < 1 << 20; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    check(lo); check(hi);
  }
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: %s exp2.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_init2(X, 53);
  mpfr_inits2(400, S, F, T, (mpfr_ptr)0);
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    check(x);
  }
  around(-0x1p-54 / M_LN2);
  around(0x1p-53 / M_LN2);
  printf("exp2: %ld inputs\n", n);
  printf("closest: %a, 2^-%.3f·2^x\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·2^x\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
