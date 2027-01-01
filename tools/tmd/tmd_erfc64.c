/* Audit of the TMD axiom of the correctly rounded binary64 erfc (Mathri/Erfc/F64/CR/TMD.lean),
   against the hard-to-round cases published by CORE-MATH (src/binary64/erfc/erfc.wc,
   https://gitlab.inria.fr/core-math/core-math).

   For each input it computes v = erfc x with MPFR at 640 bits and its distance, relative to v, to
   the nearest midpoint between consecutive binary64 numbers (`mid`) and to the nearest binary64
   (`in`), on the grid of v's binade (2^-1074 below 2^-1022). It prints the closest input of each
   kind and exits with 0 iff every input of the axiom's domain, 2^-55 <= |x| and -6 <= x <= 27.5,
   lies farther than 2^-MID from a midpoint and 2^-IN from a binary64 (the axiom: from every point
   of the 54-bit grid, `Mathri.F64.g54`).

   The inputs:
   - every listed x. The list was computed by BaCSeL with at least 43 identical bits after the round
     bit, for midpoints and binary64 numbers, so it holds every input within about 2^-95 of a point
     of the grid, relatively (for a subnormal v, within about 2^-1118 absolutely, which is more than
     2^-1022-MID), for 0x1.c5bf891b4ef6ap-55 <= x <= 0x1.b39dc41e48bfdp+4 and
     -0x1.7744f8f74e94bp+2 <= x <= -0x1.c5bf891b4ef6ap-54;
   - the 2^14 inputs on each side of the ends of the domain, of the list, and of the program's
     branches.
   Outside the list but inside the domain:
   - 2^-55 <= x < 0x1.c5bf891b4ef6ap-55: v = 1 - d with 2^-54.9 < d < 2^-54, d = 2x/sqrt(pi) up to
     a relative x^2/3; the grid points near are 1 (at d) and the midpoint 1 - 2^-54, at
     2^-54 - d ~ 1.128 (x0 - x), x0 = 2^-54 sqrt(pi)/2, at least 2^14 ulps of x (2^-107), so 2^-93,
     beyond the 2^14 inputs below x0 that the audit evaluates;
   - -0x1.c5bf891b4ef6ap-54 < x <= -2^-55: v = 1 + d, 2^-54.9 < d < 2^-53, the same with the
     midpoint 1 + 2^-53 at -2 x0;
   - -6 <= x < -0x1.7744f8f74e94bp+2: v = 2 - erfc(-x) with 2^-58 < erfc(-x) < 2^-53.9 decreasing:
     no point of the grid comes closer than at the list's end (the midpoint 2 - 2^-53 recedes, 2 is
     at erfc(-x) > 2^-58);
   - 0x1.b39dc41e48bfdp+4 < x <= 27.5: v < 2^-1075 decreasing, the grid points 0 (at v) and 2^-1075
     receding.

     cc -O2 -o tmd_erfc64 tools/tmd/tmd_erfc64.c -lmpfr -lgmp
     ./tmd_erfc64 core-math/src/binary64/erfc/erfc.wc       # prints OK and exits with 0
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

#ifndef MID
#define MID 116
#endif
#ifndef IN
#define IN 116
#endif

static mpfr_t X, F, T, U;
static long n, bad;
static double worst[2];
static char worstin[2][64];

/* the relative distance of F (positive) to the nearest midpoint (k = 0) or binary64 (k = 1), as
   -log2 */
static double dist(int k) {
  long E = mpfr_get_exp(F) - 1;
  if (E < -1022) E = -1022;
  mpfr_abs(T, F, MPFR_RNDN);
  mpfr_mul_2si(T, T, 52 - E, MPFR_RNDN);
  mpfr_frac(T, T, MPFR_RNDN); /* in [0, 1) ulps */
  if (k) {
    mpfr_ui_sub(U, 1, T, MPFR_RNDN);
    mpfr_min(U, U, T, MPFR_RNDN);
  } else {
    mpfr_sub_d(U, T, 0.5, MPFR_RNDN);
    mpfr_abs(U, U, MPFR_RNDN);
  }
  if (mpfr_zero_p(U)) return 1e9;
  mpfr_mul_2si(U, U, E - 52, MPFR_RNDN);
  mpfr_div(U, U, F, MPFR_RNDN);
  mpfr_abs(U, U, MPFR_RNDN);
  return -log2(mpfr_get_d(U, MPFR_RNDN));
}

static int in_domain(double x) {
  return isfinite(x) && fabs(x) >= 0x1p-55 && x >= -6 && x <= 27.5;
}

static void check(double x) {
  if (!in_domain(x)) return;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_erfc(F, X, MPFR_RNDN);
  n++;
  for (int k = 0; k < 2; k++) {
    double t = dist(k);
    if (t > worst[k]) { worst[k] = t; snprintf(worstin[k], sizeof worstin[k], "%a", x); }
    if (t >= (k ? IN : MID)) {
      bad++;
      if (bad <= 20) printf("within 2^-%d of a %s: %a (2^-%.3f)\n", k ? IN : MID,
                            k ? "binary64" : "midpoint", x, t);
    }
  }
}

static void around(double c) {
  double lo = c, hi = c;
  check(c);
  for (int i = 0; i < 1 << 14; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    check(lo); check(hi);
  }
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s erfc.wc [ends...]\n", argv[0]); return 2; }
  setvbuf(stdout, 0, _IOLBF, 0);
  mpfr_inits2(640, X, F, T, U, (mpfr_ptr)0);
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror(argv[1]); return 2; }
  char line[256];
  long listed = 0;
  while (fgets(line, sizeof line, f)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line || !isfinite(x)) continue;
    listed++;
    check(x);
  }
  fclose(f);
  printf("%ld listed inputs; closest 2^-%.3f (mid) at %s, 2^-%.3f (in) at %s\n", listed, worst[0],
         worstin[0], worst[1], worstin[1]);
  /* the ends of the domain, of the list, and of the program's branches (the cells of erfcx from
     7/16, the subnormal results from about 26.55), and more on the command line */
  const double ends[] = {0x1p-55, -0x1p-55, 0x1.c5bf891b4ef6ap-55, -0x1.c5bf891b4ef6ap-54,
                         0x1.b39dc41e48bfdp+4, -0x1.7744f8f74e94bp+2, -6.0, 27.5, 27.25, 0x1.cp-2,
                         -0x1.cp-2, 0x1.7cp+2, -0x1.7cp+2, 0x1.a8bp+4, 0x1.a8b12fc6e4892p+4};
  for (unsigned i = 0; i < sizeof ends / sizeof ends[0]; i++) around(ends[i]);
  for (int i = 2; i < argc; i++) around(strtod(argv[i], 0));
  printf("%ld inputs; closest to a midpoint: %s at 2^-%.3f; to a binary64: %s at 2^-%.3f\n", n,
         worstin[0], worst[0], worstin[1], worst[1]);
  if (bad) { printf("FAIL: %ld\n", bad); return 1; }
  printf("OK\n");
  return 0;
}
