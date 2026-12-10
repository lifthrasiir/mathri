/* Audit of the TMD axiom of the correctly rounded binary64 atan2 (Mathri/Atan2/F64/CR/TMD.lean)
   against the hard-to-round cases published by CORE-MATH (src/binary64/atan2/atan2.wc,
   https://gitlab.inria.fr/core-math/core-math), and a family of structured inputs.

   The axiom covers finite nonzero y, x with min(|y|,|x|)/max(|y|,|x|) >= 2^-55. For each input it
   computes v = atan2(y, x) with MPFR at 600 bits and the distance d from v to the nearest rounding
   boundary of round-to-nearest (a midpoint between consecutive binary64 numbers), relative to |v|.
   It prints the smallest d and exits with 0 iff d > 2^-224 for every input.

   Inputs:
   - every pair (y, x) of atan2.wc, with the four sign combinations and swapped, in the domain;
   - the family where y/x - (y/x)^3/3 can cancel to a midpoint up to a high order, which gives
     the closest listed cases: x = 2^-k (1 + a 2^-52) for |a| <= 64, and the 2^10 binary64 on each
     side of c 2^-e for c in {1, 1.5} and 27 <= e <= 55, both orders of y, x.

     cc -O2 -o tmd_atan2_64 tools/tmd_atan2_64.c -lmpfr -lgmp
     ./tmd_atan2_64 core-math/src/binary64/atan2/atan2.wc     # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

#define BITS 224

static mpfr_t X, Y, V, F, T;
static long n, bad;
static double worst, worsty, worstx;

static void check(double y, double x) {
  if (!isfinite(y) || !isfinite(x) || y == 0 || x == 0) return;
  double ay = fabs(y), ax = fabs(x);
  double mn = ay < ax ? ay : ax, mx = ay < ax ? ax : ay;
  /* min/max >= 2^-55, exactly: mn >= mx·2^-55 (the product is exact unless it underflows, and then
     it rounds down, which keeps the test conservative for mn below it) */
  if (mn < ldexp(mx, -55)) return;
  mpfr_set_d(Y, y, MPFR_RNDN);
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_atan2(V, Y, X, MPFR_RNDN);
  n++;
  /* |v| = (N + g)·2^(E-52), 2^E <= |v| < 2^(E+1), g in [0, 1) */
  long E = mpfr_get_exp(V) - 1;
  if (E < -1022) E = -1022;
  mpfr_abs(F, V, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* distance to the midpoint, in ulps */
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, V, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* relative */
  double t = -log2(mpfr_get_d(T, MPFR_RNDN));
  if (t > worst) { worst = t; worsty = y; worstx = x; }
  if (t >= BITS) { bad++; printf("within 2^-%d: %a, %a (2^-%.3f)\n", BITS, y, x, t); }
}

/* the eight inputs of a pair: signs and order */
static void check8(double y, double x) {
  for (int s = 0; s < 4; s++) {
    double sy = s & 1 ? -y : y, sx = s & 2 ? -x : x;
    check(sy, sx);
    check(sx, sy);
  }
}

static void family(void) {
  static const double cs[2] = {1.0, 1.5};
  for (int k = 0; k <= 1; k++)
    for (int a = -64; a <= 64; a++) {
      double x = ldexp(1.0 + ldexp((double)a, -52), -k);
      for (int ci = 0; ci < 2; ci++)
        for (int e = 27; e <= 55; e++) {
          double lo = ldexp(cs[ci], -e), hi = lo;
          check(lo, x); check(x, lo);
          for (int i = 0; i < 1 << 10; i++) {
            lo = nextafter(lo, 0); hi = nextafter(hi, INFINITY);
            check(lo, x); check(x, lo); check(hi, x); check(x, hi);
          }
        }
    }
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: %s atan2.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_inits2(53, X, Y, (mpfr_ptr)0);
  mpfr_inits2(600, V, F, T, (mpfr_ptr)0);
  char line[512];
  long listed = 0;
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *c = strchr(line, ',');
    if (!c) continue;
    *c = 0;
    char *end1, *end2;
    double y = strtod(line, &end1), x = strtod(c + 1, &end2);
    if (end1 == line || end2 == c + 1) continue;
    listed++;
    check8(y, x);
  }
  long nl = n;
  family();
  printf("atan2: %ld listed pairs, %ld inputs in the domain, %ld from the family\n", listed, nl, n - nl);
  printf("closest: %a, %a, 2^-%.3f·|atan2(y, x)|\n", worsty, worstx, worst);
  printf("%s: every input is farther than 2^-%d·|atan2(y, x)|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
