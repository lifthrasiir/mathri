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

     cc -O2 -o tmd_pi64 tools/tmd/tmd_pi64.c -lmpfr -lgmp
     ./tmd_pi64 sinpi core-math/src/binary64/sinpi/sinpi.wc     # prints OK and exits with 0

   With `in` first (./tmd_pi64 in sinpi sinpi.wc [BITS]) it audits the strict axioms of the interval
   versions (`mathri_sinpi_in` and so on) instead: d is the distance from f(x) to the nearest
   binary64 (on the subnormal grid below 2^-1022), not to the nearest midpoint, relative to |f(x)|,
   against BITS = 124 for sinpi and cospi, 122 for tanpi and 118 for pix (the accurate paths are
   within 2^-126, 2^-126 and 2^-122 relative; below 2^-60, sin(pi x) and tan(pi x) are within
   2^-118 of pi x, which the program computes within 2^-126). The inputs are the same, expanded
   the same way. Every input within 2^-BITS of a binary64 but the
   exceptions of the table of the function is a failure; for the exceptions the words of RD(f(x))
   and RU(f(x)) must be the stated ones. Exact results are no hard cases, and the program decides
   them apart: for 2^-60 <= x < 2^52 they are exactly sinpi at x in Z/2 (0 at the integers, +-1 at
   the half-integers), cospi at x in Z/2 (+-1 and 0) and tanpi at x in Z/4 (0, a pole, +-1) (Niven's
   theorem: f(x) is rational only there), and the tool fails if a listed input has an exact result
   elsewhere. It prints, besides the closest, how many listed inputs come within 2^-k of a binary64
   and, for comparison, of a midpoint, for k = 100, 104, ...: a list that holds the near-midpoint
   cases but not the near-binary64 ones shows no near-binary64 case at all. For cospi it also
   checks 2^-60, where 1 - cospi x = (pi x)^2/2 is least; on [2^-60, x0) cos(pi x) lies between
   1 - 2^-54 and 1 and its distance to the binary64 1 grows with x.
   There are no exceptions at these bounds. The closest are 0x1.bc03df34e902cp-54 for sinpi, at
   2^-111.74·|f(x)|; 0x1.b17c08c8ab938p-13 for cospi, at 2^-109.13 (and 2^-60, at 2^-117.70);
   0x1.05d3aa746e163p-38 for tanpi, at 2^-110.37; 0x1.b44453e2404e7p-1022 for pix, at 2^-107.10.
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

enum { SIN, COS, TAN, PIX };

static int kind, bits, in_mode;
static long cnt_in[8], cnt_mid[8], nexact;
static mpfr_t X, S, F, T, PI;
static long n, bad;
static double worst, worstx;

/* The exceptions of the strict axioms (in mode): the word of x > 0 and those of RD(f(x)) and
   RU(f(x)). */
typedef struct { uint64_t x, rd, ru; } exc_t;
static const exc_t *exc;
static int nexc, exc_seen[64];
static uint64_t d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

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
  if (in_mode) {
    uint64_t rd = d2u(mpfr_get_d(S, MPFR_RNDD)), ru = d2u(mpfr_get_d(S, MPFR_RNDU));
    if (kind != PIX && mpfr_zero_p(F)) { /* exact: only at Z/2 (sinpi, cospi), Z/4 (tanpi) */
      nexact++;
      if (floor(x * (kind == TAN ? 4 : 2)) != x * (kind == TAN ? 4 : 2))
        { bad++; printf("exact result off the grid: %a\n", x); }
      return;
    }
    double tm, tb;
    for (int m = 0; m < 2; m++) { /* m = 0: nearest binary64, m = 1: nearest midpoint */
      if (m == 0) {
        mpfr_ui_sub(T, 1, F, MPFR_RNDN);
        mpfr_min(T, T, F, MPFR_RNDN); /* distance to the nearest binary64, in ulps */
      } else {
        mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
        mpfr_abs(T, T, MPFR_RNDN); /* distance to the midpoint, in ulps */
      }
      mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
      mpfr_div(T, T, S, MPFR_RNDN); /* relative */
      double t = mpfr_zero_p(T) ? INFINITY : -log2(mpfr_get_d(T, MPFR_RNDN));
      if (m == 0) tb = t; else tm = t;
    }
    for (int k = 0; k < 8; k++) {
      if (tb >= 100 + 4 * k) cnt_in[k]++;
      if (tm >= 100 + 4 * k) cnt_mid[k]++;
    }
    int k = 0;
    while (k < nexc && exc[k].x != d2u(x)) k++;
    if (k < nexc) {
      int ok = rd == exc[k].rd && ru == exc[k].ru;
      if (!exc_seen[k])
        printf("exception %a: 2^-%.3f|f(x)|, RD 0x%016llx, RU 0x%016llx: %s\n", x, tb,
               (unsigned long long)rd, (unsigned long long)ru, ok ? "as stated" : "WRONG");
      exc_seen[k] = 1;
      if (!ok) bad++;
      return;
    }
    if (tb > worst) { worst = tb; worstx = x; }
    if (tb >= bits)
      { bad++; printf("within 2^-%d: %a (2^-%.3f), RD 0x%016llx, RU 0x%016llx\n", bits, x, tb,
                      (unsigned long long)rd, (unsigned long long)ru); }
    return;
  }
  mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN); /* distance to the midpoint, in ulps */
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, S, MPFR_RNDN); /* relative */
  double t = -log2(mpfr_get_d(T, MPFR_RNDN));
  if (t > worst) { worst = t; worstx = x; }
  if (t >= bits) { bad++; printf("within 2^-%d: %a (2^-%.3f)\n", bits, x, t); }
}

/* The exceptions of the strict axioms, per kind (in mode). */
static const exc_t IN_EXC_NONE[] = {{0, 0, 0}};
static const exc_t *const IN_EXC[4] = {IN_EXC_NONE, IN_EXC_NONE, IN_EXC_NONE, IN_EXC_NONE};
static const int NIN_EXC[4] = {0, 0, 0, 0};

int main(int argc, char **argv) {
  in_mode = argc > 1 && !strcmp(argv[1], "in");
  argc -= in_mode;
  argv += in_mode;
  if (argc != 3 && !(in_mode && argc == 4)) {
    fprintf(stderr, "usage: %s [in] sinpi|cospi|tanpi|pix FILE [BITS]\n", argv[0]);
    return 2;
  }
  const char *k = argv[1];
  kind = !strcmp(k, "sinpi") ? SIN : !strcmp(k, "cospi") ? COS : !strcmp(k, "tanpi") ? TAN
       : !strcmp(k, "pix") ? PIX : -1;
  if (kind < 0) { fprintf(stderr, "unknown function %s\n", k); return 2; }
  bits = kind == PIX ? 110 : 120;
  if (in_mode) {
    bits = kind == PIX ? 118 : kind == TAN ? 122 : 124;
    if (argc == 4) bits = atoi(argv[3]);
    exc = IN_EXC[kind];
    nexc = NIN_EXC[kind];
  }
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
  if (in_mode) {
    double w0 = worst, wx0 = worstx;
    if (kind == COS) { worst = 0; check(0x1p-60); }
    printf("%s: %ld inputs, %ld exact\n", k, n, nexact);
    for (int j = 0; j < 8; j++)
      printf("  within 2^-%d|f(x)|: %ld of a binary64, %ld of a midpoint\n", 100 + 4 * j, cnt_in[j],
             cnt_mid[j]);
    for (int j = 0; j < nexc; j++)
      if (!exc_seen[j]) { bad++; printf("exception 0x%016llx: not listed\n", (unsigned long long)exc[j].x); }
    if (kind == COS)
      printf("the list and the window: closest %a, 2^-%.3f|f(x)|; 2^-60 (1 - cospi x = (pi x)^2/2 "
             "least): 2^-%.3f|f(x)|\n", wx0, w0, worst);
    if (worst < w0) worst = w0, worstx = wx0;
    printf("closest but the exceptions: %a, 2^-%.3f|f(x)|\n", worstx, worst);
    printf("%s: every input but the %d exceptions is farther than 2^-%d|f(x)| from a binary64\n",
           bad ? "FAIL" : "OK", nexc, bits);
    return bad != 0;
  }
  printf("%s: %ld inputs\n", k, n);
  printf("closest: %a, 2^-%.3f|f(x)|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d|f(x)|\n", bad ? "FAIL" : "OK", bits);
  return bad != 0;
}
