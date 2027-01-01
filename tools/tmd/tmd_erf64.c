/* Audit of the TMD axiom of the correctly rounded binary64 erf (Mathri/Erf/F64/CR/TMD.lean),
   against the hard-to-round cases published by CORE-MATH (src/binary64/erf/erf.wc,
   https://gitlab.inria.fr/core-math/core-math).

   For each input it computes v = erf x with MPFR at 640 bits and its distance, relative to |v|, to
   the nearest midpoint between consecutive binary64 numbers (`mid`) and to the nearest binary64
   (`in`), on the grid of v's binade (2^-1074 below 2^-1022). It prints the closest input of each
   kind and exits with 0 iff every input of the axiom's domain, 0 < |x| < 6, lies farther than
   2^-119 from both (the axiom: from every point of the 54-bit grid, `Mathri.F64.g54`).
   The closest are 0x1.51f3182edb17ap-36 at 2^-114.22 (a midpoint) and 0x1.8430fefa15ceap-54 at
   2^-110.78 (a binary64): the bound leaves 4.8 bits for inputs the search might have missed.

   The inputs:
   - every listed x, both signs. The list was computed by BaCSeL with at least 43 identical bits
     after the round bit, for midpoints and binary64 numbers, so it holds every input within about
     2^-95 relatively, for 2^-61 <= |x| < 0x1.7afb48dc96627p+2 and for the subnormals and
     |x| < 2^-1021 (its last lines);
   - the binades the list skips, 2^-1021 <= |x| < 2^-61: there erf x = 2x/√π·(1 + c) with
     |c| <= x²/3 < 2^-123, and 2x/√π is normal, so the distance of 2x/√π (relative) is the same in
     every binade. An input of a skipped binade within 2^-MID (2^-IN) has 2x/√π within that plus
     2^-123, and erf of the same significand in [2^-61, 2^-60) within that plus 2^-121 < 2^-95, so
     it is a listed x of [2^-61, 2^-60) scaled by a power of two, as erf.wc's header says. The
     audit evaluates every such scaled x in every skipped binade;
   - the 16 smallest subnormals, and the 2^14 inputs on each side of the ends of the program's
     branches, both signs.
   From 0x1.7afb48dc96627p+2 to 6, 1 - 2^-54 < erf x < 1 with 2^-54 - erfc x growing (no midpoint
   comes closer than at the list's end) and erfc x > 2^-57 (the binary64 1). The axiom stops at 6:
   beyond, the binary64 1 comes within erfc x, and the program decides without an axiom from
   95/16, where erf x lies strictly between 1 - 2^-54 and 1.

     cc -O2 -o tmd_erf64 tools/tmd/tmd_erf64.c -lmpfr -lgmp
     ./tmd_erf64 core-math/src/binary64/erf/erf.wc       # prints OK and exits with 0
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

#define MID 119
#define IN 119

static mpfr_t X, F, T, U;
static long n, bad;
static double worst[2];
static char worstin[2][64];

/* the relative distance of F (nonzero) to the nearest midpoint (k = 0) or binary64 (k = 1), as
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

static void check(double x) {
  if (!isfinite(x) || x == 0) return;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_erf(F, X, MPFR_RNDN);
  n++;
  for (int k = 0; k < 2; k++) {
    if (fabs(x) >= 6) continue;
    double t = dist(k);
    if (t > worst[k]) { worst[k] = t; snprintf(worstin[k], sizeof worstin[k], "%a", x); }
    if (t >= (k ? IN : MID)) {
      bad++;
      if (bad <= 20) printf("within 2^-%d of a %s: %a (2^-%.3f)\n", k ? IN : MID,
                            k ? "binary64" : "midpoint", x, t);
    }
  }
}

static void check1(double x) { check(x); check(-x); }

static void around(double c) {
  double lo = c, hi = c;
  check1(c);
  for (int i = 0; i < 1 << 14; i++) {
    lo = nextafter(lo, 0); hi = nextafter(hi, INFINITY);
    check1(lo); check1(hi);
  }
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s erf.wc\n", argv[0]); return 2; }
  setvbuf(stdout, 0, _IOLBF, 0);
  mpfr_inits2(640, X, F, T, U, (mpfr_ptr)0);
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror(argv[1]); return 2; }
  char line[256];
  double tiny[4096];
  int nt = 0;
  long listed = 0;
  while (fgets(line, sizeof line, f)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line || !isfinite(x) || x == 0) continue;
    listed++;
    check1(x);
    double a = fabs(x);
    if (a >= 0x1p-61 && a < 0x1p-60 && nt < 4096) tiny[nt++] = a;
  }
  fclose(f);
  printf("%ld listed inputs, %d in [2^-61, 2^-60)\n", listed, nt);
  fflush(stdout);
  printf("listed: closest 2^-%.3f (mid), 2^-%.3f (in)\n", worst[0], worst[1]);
  for (int e = -62; e >= -1021; e--)
    for (int i = 0; i < nt; i++) check1(ldexp(tiny[i], e + 61));
  printf("scaled: closest 2^-%.3f (mid), 2^-%.3f (in)\n", worst[0], worst[1]);
  for (int i = 1; i <= 16; i++) check1(ldexp(i, -1074));
  /* the ends of the branches: the paths of the binary64 erf kernel and the end of the list */
  const double ends[] = {0x1p-61, 0x1p-30, 0x1p-4, 0x1.7cp+2, 0x1.7afb48dc96626p+2, 6.0, 0x1p-1022};
  for (unsigned i = 0; i < sizeof ends / sizeof ends[0]; i++) around(ends[i]);
  printf("%ld inputs; closest to a midpoint: %s at 2^-%.3f; to a binary64: %s at 2^-%.3f\n", n,
         worstin[0], worst[0], worstin[1], worst[1]);
  if (bad) { printf("FAIL: %ld\n", bad); return 1; }
  printf("OK\n");
  return 0;
}
