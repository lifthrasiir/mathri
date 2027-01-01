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

     cc -O2 -o tmd_atan64 tools/tmd/tmd_atan64.c -lmpfr -lgmp
     ./tmd_atan64 atan core-math/src/binary64/atan/atan.wc     # prints OK and exits with 0
     ./tmd_atan64 asin core-math/src/binary64/asin/asin.wc
     ./tmd_atan64 acos core-math/src/binary64/acos/acos.wc

   With `in` first (./tmd_atan64 in acos acos.wc) it audits the strict axioms of the interval
   versions instead (Mathri/Atan/F64/IN/TMD.lean): d is the distance to the nearest binary64, not to
   the nearest midpoint, against BITS = 132 for atan and asin and 119 for acos. Only the inputs of
   the axioms count: 2^-27 <= |x| < 2^54 for atan, 2^-26 <= |x| < 1 for asin (the lists start at
   these bounds; below them the programs need no axiom), and x != 1 for acos, where acos x = 0.
   For acos, besides the list and the inputs around the ends of the branches, it bounds every
   binade 2^e <= |x| < 2^(e+1),
   -60 <= e <= -27: there acos x = pi/2 -+ |x| -+ s(|x|), s(t) = asin t - t, and |x| is a multiple
   of g = 2^(e-52), as is every binary64 near pi/2, so the distance from acos x to a binary64 is at
   least the distance from pi/2 -+ s to gZ, for s between s(2^e) and s(2^(e+1)). A binade passes
   when that interval holds no multiple of g and is farther than 2^-BITS·2 from them. Below 2^-60,
   acos x lies within 2^-59 of pi/2, and that interval is checked the same way on the grid of the
   binary64 near pi/2.
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

static int fn, BITS, in_mode;
static mpfr_t X, Y, F, T;
static long n, bad;
static double worst, worstx;

static void check(double x) {
  if (!isfinite(x) || (fn > 0 && fabs(x) > 1)) return;
  if (in_mode && fn == 0 && (fabs(x) < 0x1p-27 || fabs(x) >= 0x1p54)) return;
  if (in_mode && fn == 1 && (fabs(x) < 0x1p-26 || fabs(x) >= 1)) return;
  if (in_mode && fn == 2 && x == 1) return;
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

/* The distance from [a, b] to gZ (g = 2^ge), or 0 if it holds a multiple of g; into D. */
static void grid_dist(mpfr_t D, mpfr_t a, mpfr_t b, long ge) {
  mpfr_t u, v, w;
  mpfr_inits2(420, u, v, w, (mpfr_ptr)0);
  mpfr_mul_2si(u, a, -ge, MPFR_RNDN);
  mpfr_mul_2si(v, b, -ge, MPFR_RNDN);
  mpfr_floor(D, u);
  mpfr_add_ui(w, D, 1, MPFR_RNDN);
  if (!mpfr_integer_p(u) && mpfr_cmp(v, w) < 0) { /* n·g < a <= b < (n+1)·g */
    mpfr_sub(u, u, D, MPFR_RNDN);    /* a/g - n */
    mpfr_sub(v, w, v, MPFR_RNDN);    /* n + 1 - b/g */
    mpfr_min(D, u, v, MPFR_RNDN);
    mpfr_mul_2si(D, D, ge, MPFR_RNDN);
  } else mpfr_set_ui(D, 0, MPFR_RNDN);
  mpfr_clears(u, v, w, (mpfr_ptr)0);
}

static void note(double t, double x) {
  n++;
  if (t > worst) { worst = t; worstx = x; }
  if (t >= BITS) { bad++; printf("within 2^-%d: the binade of %a (2^-%.3f)\n", BITS, x, t); }
}

/* the binades of acos for -60 <= e <= -27, and below 2^-60 (see the header) */
static void acos_tiny(void) {
  mpfr_t P2, s1, s2, a, b, D;
  mpfr_inits2(420, P2, s1, s2, a, b, D, (mpfr_ptr)0);
  mpfr_const_pi(P2, MPFR_RNDN);
  mpfr_div_2ui(P2, P2, 1, MPFR_RNDN);
  for (long e = -60; e <= -27; e++) {
    mpfr_set_ui_2exp(X, 1, e, MPFR_RNDN);
    mpfr_asin(s1, X, MPFR_RNDD); mpfr_sub(s1, s1, X, MPFR_RNDD);
    mpfr_set_ui_2exp(X, 1, e + 1, MPFR_RNDN);
    mpfr_asin(s2, X, MPFR_RNDU); mpfr_sub(s2, s2, X, MPFR_RNDU);
    for (int sg = 0; sg < 2; sg++) {
      if (sg) { mpfr_add(a, P2, s1, MPFR_RNDD); mpfr_add(b, P2, s2, MPFR_RNDU); }
      else { mpfr_sub(a, P2, s2, MPFR_RNDD); mpfr_sub(b, P2, s1, MPFR_RNDU); }
      grid_dist(D, a, b, e - 52);
      mpfr_div_2ui(D, D, 1, MPFR_RNDN); /* relative: acos x < 2 */
      double x = sg ? -ldexp(1, (int)e) : ldexp(1, (int)e);
      note(mpfr_zero_p(D) ? 1e9 : -log2(mpfr_get_d(D, MPFR_RNDN)), x);
    }
  }
  /* |x| < 2^-60: acos x in [pi/2 - 2^-59, pi/2 + 2^-59] */
  mpfr_set_ui_2exp(D, 1, -59, MPFR_RNDN);
  mpfr_sub(a, P2, D, MPFR_RNDD); mpfr_add(b, P2, D, MPFR_RNDU);
  grid_dist(D, a, b, -52);
  mpfr_div_2ui(D, D, 1, MPFR_RNDN);
  note(mpfr_zero_p(D) ? 1e9 : -log2(mpfr_get_d(D, MPFR_RNDN)), 0x1p-61);
  mpfr_clears(P2, s1, s2, a, b, D, (mpfr_ptr)0);
}

int main(int argc, char **argv) {
  in_mode = argc == 4 && strcmp(argv[1], "in") == 0;
  argv += in_mode; argc -= in_mode;
  if (argc != 3) { fprintf(stderr, "usage: %s [in] atan|asin|acos FILE.wc\n", argv[0]); return 2; }
  if (!strcmp(argv[1], "atan")) { fn = 0; BITS = 122; }
  else if (!strcmp(argv[1], "asin")) { fn = 1; BITS = 117; }
  else if (!strcmp(argv[1], "acos")) { fn = 2; BITS = 117; }
  else { fprintf(stderr, "unknown function %s\n", argv[1]); return 2; }
  if (in_mode) BITS = fn == 2 ? 119 : 132;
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
  if (in_mode && fn == 2) acos_tiny();
  printf("%s: %ld inputs\n", argv[1], n);
  printf("closest: %a, 2^-%.3f·|f(x)|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|f(x)|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
