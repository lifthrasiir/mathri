/* Audit of the TMD axiom of the correctly rounded binary64 log2 (Mathri/Log2/F64/CR/TMD.lean)
   against the hard-to-round cases published by CORE-MATH (src/binary64/log2/log2.wc,
   https://gitlab.inria.fr/core-math/core-math).

   The file lists significands: with x0 in [1/2, 1), every x0·2^e is a hard case when x0 is, since
   log2(x0·2^e) = log2 x0 + e (CORE-MATH's check_special.c scales them the same way). For each listed
   x0 and every e with x0·2^e a positive finite binary64 it computes y = log2 x0 + e with MPFR (log2 x0
   at 400 bits, the sum exact) and the distance d from y to the nearest rounding boundary of
   round-to-nearest (a midpoint between consecutive binary64 numbers), relative to |y|. It prints
   the smallest d and exits with 0 iff d > 2^-BITS for every input. Powers of two are skipped:
   log2 x is an integer there, a binary64 number.

   Besides the list it checks the 2^20 inputs on each side of 1, where log2 x is (x - 1)/log 2 up to
   a relative 2^-53, and the 2^20 inputs below 2^-1022 and above 2^-1074 (the subnormals).

   With `in` first (./tmd_log2 in log2.wc) it audits the strict axiom of mathri_log2_in instead
   (Mathri/Log2/F64/IN/TMD.lean): d is the distance to the nearest binary64, not to the nearest
   midpoint, against the same bound.

     cc -O2 -o tmd_log2 tools/tmd/tmd_log2.c -lmpfr -lgmp
     ./tmd_log2 [in] core-math/src/binary64/log2/log2.wc     # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

static int in_mode, bits;
enum { BITS_IN = 114, BITS = 114 };

static mpfr_t X, L0, Y, F, T;
static long n, bad;
static double worst, worstx;

/* y = log2 x, |y| > 0, exactly in Y: record its distance to the nearest midpoint */
static void dist(double x) {
  n++;
  /* |y| = (N + g)·2^(E-52), 2^E <= |y| < 2^(E+1), g in [0, 1) (no subnormal results here) */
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
  if (t > worst) { worst = t; worstx = x; }
  if (t >= bits) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", bits, x, t); }
}

static void check(double x) {
  if (!(x > 0) || !isfinite(x)) return;
  int e;
  if (frexp(x, &e) == 0.5) return; /* a power of two */
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_log2(Y, X, MPFR_RNDN);
  dist(x);
}

/* Every x0·2^e, x0 in [1/2, 1) not a power of two. */
static void scaled(double x) {
  if (!(x > 0) || !isfinite(x)) return;
  int e0;
  double x0 = frexp(x, &e0);
  if (x0 == 0.5) return;
  mpfr_set_d(X, x0, MPFR_RNDN);
  mpfr_log2(L0, X, MPFR_RNDN);
  for (int e = -1073; e <= 1024; e++) {
    double xe = ldexp(x0, e);
    if (xe == 0 || !isfinite(xe) || frexp(xe, &e0) != x0) continue; /* not exact: below the grid */
    mpfr_add_si(Y, L0, e, MPFR_RNDN); /* exact: Y has room for every bit */
    dist(xe);
  }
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
  if (argc != 2 + in_mode) { fprintf(stderr, "usage: %s [in] log2.wc\n", argv[0]); return 2; }
  argv += in_mode;
  bits = in_mode ? BITS_IN : BITS;
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_init2(X, 53);
  mpfr_init2(L0, 400);
  mpfr_init2(Y, 420);
  mpfr_inits2(420, F, T, (mpfr_ptr)0);
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    scaled(x);
  }
  mpfr_set_prec(Y, 400);
  around(1.0);
  around(0x1p-1022);
  printf("log2: %ld inputs\n", n);
  printf("closest: %a, 2^-%.3f·|log2 x|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|log2 x|\n", bad ? "FAIL" : "OK", bits);
  return bad != 0;
}
