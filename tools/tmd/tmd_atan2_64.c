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

     cc -O2 -o tmd_atan2_64 tools/tmd/tmd_atan2_64.c -lmpfr -lgmp
     ./tmd_atan2_64 core-math/src/binary64/atan2/atan2.wc     # prints OK and exits with 0

   With `in` first (./tmd_atan2_64 in atan2.wc [BITS]) it audits the strict axiom of the interval
   version (`mathri_atan2_in`) instead: d is the distance from v to the nearest binary64, not to the
   nearest midpoint, against the same BITS = 224 (the accurate path fails rather than answer within
   about 2^-227). The inputs are the same: the listed pairs and the family. The family is the one
   of the midpoints; it also holds the pairs whose quotient y/x is exactly a binary64 q (y = c 2^-e,
   x = 2^-k, so that atan2 is atan q = q - q^3/3 + ..., which is as close to a binary64 as the
   one-argument atan: 2^-126 at worst) and the pairs around them, and a second family for the
   binary64: y near (1 + j/8) 2^-e for 20 <= e <= 40, where the cubic term is a short binary
   fraction as for 1.875 in the one-argument functions, with the same x and windows. Every pair within 2^-BITS of a
   binary64 but the exceptions of the table is a failure; for the exceptions the words of RD(v) and
   RU(v) must be the stated ones. It prints, besides the closest, how many inputs come within
   2^-k of a binary64 and, for comparison, of a midpoint, k = 100, 108, ...
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

#define BITS 224

static int in_mode, bits = BITS;
static mpfr_t X, Y, V, F, T;
static long n, bad;
static double worst, worsty, worstx;
static long cnt_in[8], cnt_mid[8]; /* in mode: within 2^-(100 + 8k) of a binary64 and of a midpoint */

/* The exceptions of the strict axiom (in mode): the words of y and x and those of RD(v) and RU(v). */
typedef struct { uint64_t y, x, rd, ru; } exc_t;
static const exc_t IN_EXC[] = {{0, 0, 0, 0}};
static const int NIN_EXC = 0;
static int exc_seen[64];
static uint64_t d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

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
  if (in_mode) {
    uint64_t rd = d2u(mpfr_get_d(V, MPFR_RNDD)), ru = d2u(mpfr_get_d(V, MPFR_RNDU));
    double tt[2];
    for (int m = 0; m < 2; m++) { /* m = 0: nearest binary64, m = 1: nearest midpoint */
      if (m == 0) {
        mpfr_ui_sub(T, 1, F, MPFR_RNDN);
        mpfr_min(T, T, F, MPFR_RNDN); /* distance to the nearest binary64, in ulps */
      } else {
        mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
        mpfr_abs(T, T, MPFR_RNDN);
      }
      mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
      mpfr_div(T, T, V, MPFR_RNDN);
      mpfr_abs(T, T, MPFR_RNDN);
      tt[m] = mpfr_zero_p(T) ? INFINITY : -log2(mpfr_get_d(T, MPFR_RNDN));
    }
    for (int k = 0; k < 8; k++) {
      if (tt[0] >= 100 + 8 * k) cnt_in[k]++;
      if (tt[1] >= 100 + 8 * k) cnt_mid[k]++;
    }
    int k = 0;
    while (k < NIN_EXC && !(IN_EXC[k].y == d2u(y) && IN_EXC[k].x == d2u(x))) k++;
    if (k < NIN_EXC) {
      int ok = rd == IN_EXC[k].rd && ru == IN_EXC[k].ru;
      if (!exc_seen[k])
        printf("exception %a, %a: 2^-%.3f, RD 0x%016llx, RU 0x%016llx: %s\n", y, x, tt[0],
               (unsigned long long)rd, (unsigned long long)ru, ok ? "as stated" : "WRONG");
      exc_seen[k] = 1;
      if (!ok) bad++;
      return;
    }
    if (tt[0] > worst) { worst = tt[0]; worsty = y; worstx = x; }
    if (tt[0] >= bits)
      { bad++; printf("within 2^-%d: %a, %a (2^-%.3f), RD 0x%016llx, RU 0x%016llx\n", bits, y, x,
                      tt[0], (unsigned long long)rd, (unsigned long long)ru); }
    return;
  }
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

/* In mode, a second family for the near-binary64 inputs: the cubic term c^3/3·2^-3e of
   y/x - (y/x)^3/3 with y near c·2^-e is a short binary fraction for c = 1 + j/8, as 1.875 for the
   one-argument functions (0x1.e000000000546p-21 for atan); the same x and windows with the 2^8
   binary64 on each side, for 20 <= e <= 40, where that term is not yet below the ulp. */
static void family_in(void) {
  for (int k = 0; k <= 1; k++)
    for (int a = -64; a <= 64; a++) {
      double x = ldexp(1.0 + ldexp((double)a, -52), -k);
      for (int j = 0; j < 8; j++)
        for (int e = 20; e <= 40; e++) {
          double lo = ldexp(1.0 + j / 8.0, -e), hi = lo;
          check(lo, x); check(x, lo);
          for (int i = 0; i < 1 << 8; i++) {
            lo = nextafter(lo, 0); hi = nextafter(hi, INFINITY);
            check(lo, x); check(x, lo); check(hi, x); check(x, hi);
          }
        }
    }
}

int main(int argc, char **argv) {
  in_mode = argc > 1 && !strcmp(argv[1], "in");
  argc -= in_mode;
  argv += in_mode;
  if (in_mode && argc == 3) bits = atoi(argv[2]), argc--;
  if (argc != 2) { fprintf(stderr, "usage: %s [in] atan2.wc [BITS]\n", argv[0]); return 2; }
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
  if (in_mode) family_in();
  printf("atan2: %ld listed pairs, %ld inputs in the domain, %ld from the %s\n", listed, nl, n - nl,
         in_mode ? "families" : "family");
  if (in_mode) {
    for (int k = 0; k < 8; k++)
      printf("  within 2^-%d|v|: %ld of a binary64, %ld of a midpoint\n", 100 + 8 * k, cnt_in[k],
             cnt_mid[k]);
    for (int k = 0; k < NIN_EXC; k++)
      if (!exc_seen[k]) { bad++; printf("exception %d: not listed\n", k); }
    printf("closest but the exceptions: %a, %a, 2^-%.3f·|atan2(y, x)|\n", worsty, worstx, worst);
    printf("%s: every input but the %d exceptions is farther than 2^-%d·|atan2(y, x)| from a "
           "binary64\n", bad ? "FAIL" : "OK", NIN_EXC, bits);
    return bad != 0;
  }
  printf("closest: %a, %a, 2^-%.3f·|atan2(y, x)|\n", worsty, worstx, worst);
  printf("%s: every input is farther than 2^-%d·|atan2(y, x)|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
