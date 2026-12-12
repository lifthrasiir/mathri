/* Audit of the TMD axiom of the correctly rounded binary64 pow (Mathri/Pow/F64/CR/TMD.lean) against
   the hard-to-round cases published by CORE-MATH (src/binary64/pow/pow.wc,
   https://gitlab.inria.fr/core-math/core-math).

   The axiom covers finite x > 0 and finite y with biased exponent 953 <= be(y) <= 1086
   (2^-70 <= |y| < 2^64) and |y·log2 x| <= 1100: no midpoint m of binary64 lies within
   2^-248·x^y of x^y unless x^y = m. For each input it computes v = x^y with MPFR at 1200 bits,
   which holds every midpoint exactly, so v is a midpoint iff mpfr_pow is exact and v is an odd
   multiple of the half step. Otherwise it takes the distance d from v to the nearest midpoint,
   relative to v. It prints the smallest d and exits with 0 iff d > 2^-248 for every input that is
   not a midpoint.

   Inputs: every pair (x, y) of pow.wc with |x| and both signs of y, in the domain.

     cc -O2 -o tmd_pow64 tools/tmd_pow64.c -lmpfr -lgmp -lm
     ./tmd_pow64 core-math/src/binary64/pow/pow.wc     # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

#define BITS 248

static mpfr_t X, Y, V, F, T, L;
static long n, mids, bad;
static double worst, worstx, worsty;

static void check(double x, double y) {
  if (!isfinite(x) || !isfinite(y) || !(x > 0)) return;
  int be = (int)(((union { double d; unsigned long long u; }){ .d = y }.u >> 52) & 2047);
  if (be < 953 || be > 1086) return;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_set_d(Y, y, MPFR_RNDN);
  /* |y·log2 x| <= 1100, decided at 1200 bits (a margin far beyond any tie at 1100) */
  mpfr_log2(L, X, MPFR_RNDN);
  mpfr_mul(L, L, Y, MPFR_RNDN);
  if (mpfr_cmpabs_ui(L, 1100) > 0) return;
  int inexact = mpfr_pow(V, X, Y, MPFR_RNDN);
  n++;
  /* the half step 2^q: v in [2^(e-1), 2^e), q = e - 54, at least -1075 (subnormal) */
  long q = mpfr_get_exp(V) - 54;
  if (q < -1075) q = -1075;
  /* t = v/2^q; the midpoints are the odd t */
  mpfr_mul_2si(F, V, -q, MPFR_RNDN);
  if (!inexact && mpfr_integer_p(F)) {
    mpfr_div_2ui(T, F, 1, MPFR_RNDN);
    if (!mpfr_integer_p(T)) { mids++; return; }
  }
  /* the nearest odd integer to t: 2·round((t - 1)/2) + 1 */
  mpfr_sub_ui(T, F, 1, MPFR_RNDN);
  mpfr_div_2ui(T, T, 1, MPFR_RNDN);
  mpfr_rint(T, T, MPFR_RNDN);
  mpfr_mul_2ui(T, T, 1, MPFR_RNDN);
  mpfr_add_ui(T, T, 1, MPFR_RNDN);
  mpfr_sub(T, F, T, MPFR_RNDN);
  mpfr_mul_2si(T, T, q, MPFR_RNDN);
  mpfr_div(T, T, V, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* relative */
  long ex;
  double m = mpfr_get_d_2exp(&ex, T, MPFR_RNDN);
  double t = -(log2(m) + ex);
  if (t > worst) { worst = t; worstx = x; worsty = y; }
  if (t >= BITS) { bad++; printf("within 2^-%d: %a, %a (2^-%.3f)\n", BITS, x, y, t); }
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: %s pow.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_inits2(53, X, Y, (mpfr_ptr)0);
  mpfr_inits2(1200, V, F, T, L, (mpfr_ptr)0);
  char line[512];
  long listed = 0;
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *c = strchr(line, ',');
    if (!c) continue;
    *c = 0;
    char *end1, *end2;
    double x = strtod(line, &end1), y = strtod(c + 1, &end2);
    if (end1 == line || end2 == c + 1) continue;
    listed++;
    check(fabs(x), y);
    check(fabs(x), -y);
  }
  printf("pow: %ld listed pairs, %ld inputs in the domain, %ld of them midpoints\n", listed, n, mids);
  printf("closest: %a, %a, 2^-%.3f·x^y\n", worstx, worsty, worst);
  printf("%s: every input not a midpoint is farther than 2^-%d·x^y\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
