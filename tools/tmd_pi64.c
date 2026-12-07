/* Audit of the TMD axioms of the correctly rounded binary64 sinpi, cospi and tanpi
   (Mathri/Pi/F64/CR/TMD.lean) against the hard-to-round cases published by CORE-MATH
   (src/binary64/<fn>/<fn>.wc, https://gitlab.inria.fr/core-math/core-math).

   For every input x it computes f(x) with MPFR at 400 bits and the distance d(x) from f(x) to the
   nearest rounding boundary of round-to-nearest (a midpoint between consecutive binary64 numbers,
   on the subnormal grid below 2^-1022), relative to |f(x)|. It prints the smallest d(x) and exits
   with 0 iff d(x) > 2^-BITS for every input.

     sinpi, cospi, tanpi FILE   the axiom on 2^-60 <= x < 2^52 (x not a zero or pole), BITS = 120;
     pix FILE                   the axiom of pi·x on 0 < x < 2^-60, BITS = 110 (FILE: sinpi.wc).

   The files list positive inputs only (the functions are odd or even); which inputs they claim
   to hold is stated in their comments, and this tool expands them as they say:

   * sinpi.wc: set (a), the subnormal range, and set (b), the binade [2^-1022, 2^-1021), where
     sinpi(x) is pi·x up to 2^-106: the hard cases of the binade 2^e·[2^-1022, 2^-1021) are those
     of (b) times 2^e. Set (c) and what follows: [2^-53, 2^52). For pix, (a) and (b) scaled up to
     the binade [2^-61, 2^-60); for sinpi, (b) scaled to the binades of [2^-60, 2^-53).
   * cospi.wc: [x0, 2^52) with x0 = 0x1.ccf6429be6621p-29, about 2^-27/pi, where cos(pi·x)
     crosses the midpoint 1 - 2^-54. Below x0 the value lies in (1 - 2^-54, 1] and only the
     inputs just below x0 come near the midpoint: the tool adds the 2^20 inputs below x0.
   * tanpi.wc: the binade [2^-55, 2^-54) (tan(pi·x) is pi·x up to 2^-105 there and below), which
     the tool scales to the binades of [2^-60, 2^-30); everything else on [2^-54, 2^52); and
     tanpi(1 - x) = -tanpi(x), so 1 - x for every listed x in (0, 1/2) where 1 - x is exact.

     cc -O2 -o tmd_pi64 tools/tmd_pi64.c -lmpfr -lgmp
     ./tmd_pi64 sinpi core-math/src/binary64/sinpi/sinpi.wc     # prints OK and exits with 0
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

enum { SIN, COS, TAN, PIX };

static int kind, bits;
static mpfr_t X, S, F, T, PI;
static long n, bad;
static double worst, worstx;

/* Whether x is a zero or pole of the function (then it is exact, not a hard case). */
static int special(double x) {
  int integer = floor(x) == x, half = !integer && floor(2 * x) == 2 * x;
  if (kind == SIN) return integer;
  if (kind == COS) return half;
  if (kind == TAN) return integer || half;
  return 0;
}

static void check(double x) {
  if (!isfinite(x) || x <= 0) return;
  if (kind == PIX ? x >= 0x1p-60 : (x < 0x1p-60 || x >= 0x1p52)) return;
  if (special(x)) return;
  n++;
  mpfr_set_d(X, x, MPFR_RNDN);
  switch (kind) {
  case SIN: mpfr_sinpi(S, X, MPFR_RNDN); break;
  case COS: mpfr_cospi(S, X, MPFR_RNDN); break;
  case TAN: mpfr_tanpi(S, X, MPFR_RNDN); break;
  default: mpfr_mul(S, X, PI, MPFR_RNDN); break;
  }
  mpfr_abs(S, S, MPFR_RNDN);
  /* |f(x)| = (N + g)·2^(E-52), 2^E <= |f(x)| < 2^(E+1) (E >= -1022), g in [0, 1) */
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
  if (t >= bits) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", bits, x, t); }
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: %s sinpi|cospi|tanpi|pix FILE\n", argv[0]); return 2; }
  const char *k = argv[1];
  kind = !strcmp(k, "sinpi") ? SIN : !strcmp(k, "cospi") ? COS : !strcmp(k, "tanpi") ? TAN
       : !strcmp(k, "pix") ? PIX : -1;
  if (kind < 0) { fprintf(stderr, "unknown function %s\n", k); return 2; }
  bits = kind == PIX ? 110 : 120;
  FILE *in = fopen(argv[2], "r");
  if (!in) { perror(argv[2]); return 2; }
  mpfr_init2(X, 53);
  mpfr_inits2(400, S, F, T, PI, (mpfr_ptr)0);
  mpfr_const_pi(PI, MPFR_RNDN);
  char line[512];
  int set = 0; /* sinpi: 'a', 'b', 'c' */
  while (fgets(line, sizeof line, in)) {
    if (kind == SIN || kind == PIX) {
      if (strstr(line, "# (a) worst cases")) set = 'a';
      else if (strstr(line, "# (b) worst cases")) set = 'b';
      else if (strstr(line, "# (c) worst cases")) set = 'c';
    }
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line || !isfinite(x)) continue;
    x = fabs(x);
    if (kind == PIX) {
      if (set == 'a') check(x);
      else if (set == 'b') for (int e = 0; e < 1024; e++) check(ldexp(x, e));
    } else if (kind == SIN) {
      if (set == 'b') for (int e = 0; e < 1024; e++) check(ldexp(x, e));
      else if (set != 'a') check(x);
    } else if (kind == COS) {
      check(x);
    } else {
      if (x >= 0x1p-55 && x < 0x1p-54) for (int e = -7; e <= 24; e++) check(ldexp(x, e));
      else check(x);
      if (x > 0 && x < 0.5 && (1 - x) + x == 1 && 1 - (1 - x) == x) check(1 - x);
    }
  }
  if (kind == COS) {
    double x = 0x1.ccf6429be6621p-29;
    for (int i = 0; i < 1 << 20; i++) { x = nextafter(x, 0); check(x); }
  }
  printf("%s: %ld inputs\n", k, n);
  printf("closest: %a, 2^-%.3f|f(x)|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d|f(x)|\n", bad ? "FAIL" : "OK", bits);
  return bad != 0;
}
