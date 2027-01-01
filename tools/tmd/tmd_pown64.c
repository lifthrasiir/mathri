/* Audit of the TMD axioms of the binary64 pown for |n| > 2^53 (`pown_tmd` in
   Mathri/Pow/F64/CR/TMD.lean, `pown_in_tmd` in Mathri/Pow/F64/IN/TMD.lean) against the list of
   hard-to-round cases that the search of pown-big in https://github.com/lifthrasiir/mathri-tmd
   found, its release pown-big-wc (pown.wc.xz):

   for a finite x > 0 other than 1 and an integer n, 2^53 < |n|, -2^63 <= n < 2^63, with
   -1077 <= n·log2 x <= 1025, no midpoint of binary64 (the overflow threshold and 2^-1075
   included) and no finite binary64 lies within 2^-248·x^n of x^n.

   Such an x is 1 + k·2^-52 (k <= 373) or 1 - k·2^-53 (k <= 746): the tool finds these bounds itself.
   The list is complete down to a distance of 2^-101·x^n. The tool

   * recomputes with MPFR, at 400 bits, the distance from x^n to the nearest midpoint and to the
     nearest binary64 (relative to x^n) for every line, and requires that the nearer one is the
     listed m = -log2(distance), that the line is in the domain, that the lines are sorted without
     duplicates, and that both distances exceed 2^-248;
   * compares, for each x and each sign of n, the number of lines with m > 101 with that expected of
     random fractions, which a part of the range left out would lower: it prints the chi-square over
     the pairs (x, sign), the largest deviation in standard deviations, and the total, and fails if
     the total or a pair is off by more than 6 or the chi-square by more than 6 of its own.

     cc -O2 -o tmd_pown64 tools/tmd/tmd_pown64.c -lmpfr -lgmp -lm
     xz -dk pown.wc.xz
     ./tmd_pown64 pown.wc       # about 20 s; prints OK, exits with 0
*/
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MPFR_USE_INTMAX_T
#include <mpfr.h>

#define BITS 248
#define MLIST 101 /* the list is complete for m > MLIST */
#define KMAX 1000
#define TLO (-1077.0)
#define THI 1025.0

static mpfr_t X, N, L, V, F, T;

/* -log2 of |v/2^q - r|·2^q/v, for F = v/2^q and r in T; infinity if they are equal. */
static double dist(long q) {
  mpfr_sub(T, F, T, MPFR_RNDN);
  if (mpfr_zero_p(T)) return INFINITY;
  mpfr_mul_2si(T, T, q, MPFR_RNDN);
  mpfr_div(T, T, V, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN);
  long ex;
  double m = mpfr_get_d_2exp(&ex, T, MPFR_RNDN);
  return -(log2(m) + ex);
}

/* The integral from a to b of the chance that a random result at 2^t lies within 2^-MLIST of its
   size from a midpoint or a binary64: 2·2^-MLIST·2^(t - q) for boundaries at the multiples of 2^q,
   q = floor(t) - 53, at least -1075; none from 2^1024 on. */
static double chance(double a, double b) {
  double s = 0;
  if (a < TLO) a = TLO;
  if (b > 1024) b = 1024;
  while (a < b) {
    double fl = floor(a), e = fmin(b, fl + 1), q = fmax(fl, -1022) - 53;
    /* below the least boundary 2^-1075 a result is near no other one: within 2^-MLIST of it only */
    if (fl >= -1075) s += (exp2(e - q) - exp2(a - q)) / M_LN2;
    a = e;
  }
  return s * exp2(1 - MLIST);
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: %s pown.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  mpfr_init2(X, 53);
  mpfr_init2(N, 64);
  mpfr_inits2(400, L, V, F, T, (mpfr_ptr)0);
  static long cnt[2][2][KMAX + 1]; /* [x < 1][n < 0][k] */
  char line[512];
  long lines = 0, over = 0, bad = 0;
  double wm = 0, wmx = 0, wb = 0, wbx = 0, px = 0;
  int64_t wmn = 0, wbn = 0, pn = 0;
  while (fgets(line, sizeof line, in)) {
    if (line[0] == '#') continue;
    char *e1, *e2;
    double x = strtod(line, &e1);
    int64_t n = strtoll(e1, &e2, 10);
    char *h = strchr(e2, '#');
    if (e1 == line || e2 == e1 || !h) { bad++; printf("bad line: %s", line); continue; }
    double listed = atof(h + 1);
    lines++;
    if (!(x > px || (x == px && n > pn))) { bad++; printf("not sorted: %s", line); }
    px = x, pn = n;
    int lt = x < 1;
    double k = lt ? (1 - x) * 0x1p53 : (x - 1) * 0x1p52;
    mpfr_set_d(X, x, MPFR_RNDN);
    mpfr_log2(L, X, MPFR_RNDN);
    mpfr_set_sj(N, n, MPFR_RNDN);
    mpfr_mul(L, L, N, MPFR_RNDN);
    if (!(x > 0) || x == 1 || k != floor(k) || k > KMAX ||
        (n <= INT64_C(1) << 53 && n >= -(INT64_C(1) << 53)) ||
        mpfr_cmp_d(L, TLO) < 0 || mpfr_cmp_d(L, THI) > 0) {
      bad++;
      printf("outside the domain: %s", line);
      continue;
    }
    mpfr_pow(V, X, N, MPFR_RNDN);
    /* the half step 2^q; the boundaries are the integers of F = v/2^q, the midpoints the odd ones */
    long q = mpfr_get_exp(V) - 54;
    if (q < -1075) q = -1075;
    mpfr_mul_2si(F, V, -q, MPFR_RNDN);
    /* nearest even integer (a binary64) */
    mpfr_div_2ui(T, F, 1, MPFR_RNDN);
    mpfr_rint(T, T, MPFR_RNDN);
    mpfr_mul_2ui(T, T, 1, MPFR_RNDN);
    if (mpfr_get_exp(V) >= 1024) { /* 2^1024 is no binary64: the largest is (2^53 - 1)·2^971 */
      mpfr_set_ui_2exp(L, 1, 1024 - q, MPFR_RNDN);
      if (mpfr_cmp(T, L) >= 0) mpfr_sub_ui(T, L, 2, MPFR_RNDN);
    }
    double b = dist(q);
    /* nearest odd integer (a midpoint) */
    mpfr_sub_ui(T, F, 1, MPFR_RNDN);
    mpfr_div_2ui(T, T, 1, MPFR_RNDN);
    mpfr_rint(T, T, MPFR_RNDN);
    mpfr_mul_2ui(T, T, 1, MPFR_RNDN);
    mpfr_add_ui(T, T, 1, MPFR_RNDN);
    if (mpfr_get_exp(V) > 1024) { /* past 2^1024: the overflow threshold */
      mpfr_set_ui_2exp(T, 1, 1024 - q, MPFR_RNDN);
      mpfr_set_ui_2exp(L, 1, 970 - q, MPFR_RNDN);
      mpfr_sub(T, T, L, MPFR_RNDN);
    }
    double m = dist(q);
    if (m > wm) wm = m, wmx = x, wmn = n;
    if (b > wb) wb = b, wbx = x, wbn = n;
    double c = fmax(m, b);
    if (fabs(c - listed) > 0.0051) { bad++; printf("listed %.2f, found %.4f: %s", listed, c, line); }
    if (c >= BITS) { bad++; printf("within 2^-%d: %s", BITS, line); }
    if (c > MLIST) over++, cnt[lt][n < 0][(int)k]++;
  }
  fclose(in);
  /* the counts */
  double chi = 0, tot = 0, var = 0, wz = 0;
  long pairs = 0, kmax[2] = {0, 0}, wk = 0;
  for (int lt = 0; lt < 2; lt++)
    for (int neg = 0; neg < 2; neg++)
      for (int k = 1; k <= KMAX; k++) {
        double l = log1p(lt ? -k * 0x1p-53 : k * 0x1p-52) / M_LN2 * (neg ? -1 : 1);
        double a = l * 0x1p53, b = l * 0x1p63, lo = fmin(a, b), hi = fmax(a, b);
        long c = cnt[lt][neg][k];
        if (a < TLO || a > THI) { /* no such n */
          if (c) { bad++; printf("lines for k = %d outside the domain\n", k); }
          continue;
        }
        if (k > kmax[lt]) kmax[lt] = k;
        double ex = chance(lo, hi) / fabs(l);
        tot += ex;
        if (ex < 5) { if (c > 30) bad++; continue; }
        double z = (c - ex) / sqrt(ex);
        pairs++;
        chi += z * z;
        var += 2 + 1 / ex; /* the variance of z^2 for a Poisson count */
        if (fabs(z) > fabs(wz)) wz = z, wk = (lt ? -k : k);
      }
  double zt = (over - tot) / sqrt(tot), zc = (chi - pairs) / sqrt(var);
  if (fabs(zt) > 6 || fabs(wz) > 6 || fabs(zc) > 6) bad++;
  printf("pown, |n| > 2^53: %ld lines, x = 1 + k·2^-52 for k <= %ld and 1 - k·2^-53 for k <= %ld\n",
         lines, kmax[0], kmax[1]);
  printf("closest to a midpoint: %a, %" PRId64 ", 2^-%.3f·x^n\n", wmx, wmn, wm);
  printf("closest to a binary64: %a, %" PRId64 ", 2^-%.3f·x^n\n", wbx, wbn, wb);
  printf("within 2^-%d·x^n: %ld, expected %.0f (%+.2f sd); %ld pairs (x, sign of n) with 5 expected "
         "or more: chi-square %.0f (%+.2f sd), largest deviation %+.2f sd (k = %ld)\n",
         MLIST, over, tot, zt, pairs, chi, zc, wz, wk);
  printf("%s: every line is as listed and farther than 2^-%d·x^n from a midpoint and a binary64\n",
         bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
