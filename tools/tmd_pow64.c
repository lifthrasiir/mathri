/* Audit of the TMD axiom of the correctly rounded binary64 pow (Mathri/Pow/F64/CR/TMD.lean) against
   the hard-to-round cases of x^n that Vincent Lefèvre's searches found: those CORE-MATH lists in
   src/binary64/pow/pow.wc (https://gitlab.inria.fr/core-math/core-math) and his
   hrcases-powint.xz (https://www.vinc17.net/research/testlibm/hrcases/).

   The axiom covers finite x > 0 and an integer y = n with -180 <= n <= -3 or 4 <= n <= 13113, and
   |n·log2 x| <= 1100: no midpoint m of binary64 lies within 2^-248·x^n of x^n unless x^n = m.
   For each input it computes v = x^n with MPFR at 1200 bits, which holds every midpoint exactly,
   so v is a midpoint iff mpfr_pow is exact and v is an odd multiple of the half step. Otherwise it
   takes the distance d from v to the nearest midpoint, relative to v. It prints the smallest d and
   exits with 0 iff d > 2^-248 for every input that is not a midpoint, and every n of the domain
   has listed cases (a search of an exponent lists some cases down to its threshold, about
   2^-100·x^n).

   Inputs: every pair (x, y) of pow.wc with |x| and both signs of y, in the domain; and every
   entry pNNN (x^NNN) and qNNN (x^-NNN) of hrcases-powint, decompressed, with x in [1, 2) in binary.

     cc -O2 -o tmd_pow64 tools/tmd_pow64.c -lmpfr -lgmp -lm
     xz -dk hrcases-powint.xz
     ./tmd_pow64 core-math/src/binary64/pow/pow.wc hrcases-powint     # prints OK, exits with 0

   With `in` first (./tmd_pow64 in pow.wc [BITS]) it audits, on the wider domain below (finite
   y with biased exponent 953 <= be(y) <= 1086, 2^-70 <= |y| < 2^64, and |y·log2 x| <= 1100), the strict axiom of the interval
   versions (`mathri_pow_in`, `mathri_powr_in`, `mathri_pown_in`) instead: for the same inputs
   (x > 0, finite y with 2^-70 <= |y| < 2^64 and |y·log2 x| <= 1100, results below 2^1024), d is the
   distance from x^y to the nearest binary64, on the grid of the subnormals below 2^-1022, relative
   to x^y, against the same BITS = 248. A result that is exactly a binary64 is no hard case: the
   exact path of the program decides it, so the tool counts these as `exact` (by x a power of two
   and y an integer: x^y is exact there iff the exponent and the significand fit, and these
   classes hold nearly all, the others being x = r^(2^j) with y = a/2^j) and does not test them. Every other input within 2^-BITS of a binary64 but the
   exceptions of the table is a failure; for the exceptions the words of RD(x^y) and RU(x^y) must
   be the stated ones. It prints, besides the closest, how many inputs come within 2^-k of a
   binary64 and, for comparison, of a midpoint, k = 100, 112, ...
   There are no exceptions at BITS = 248: of 761975 inputs 152307 are exact and the closest of the
   others is pow(0x1.ffffffffffff8p-1, -0x1.ffffffffffffbp-3), at 2^-206.46·x^y, in the family
   x = 1 +- 8N ulp, y = -1/4 -+ 5N ulp (the list's comment: up to 153 identical bits).
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

#define BITS 248

static int in_mode, bits = BITS;
static mpfr_t X, Y, V, F, T, L;
static long n, mids, bad, nexact, ex_p2, ex_int, ex_both;
static double worst, worstx, worsty;
static long cnt_in[8], cnt_mid[8]; /* in mode: within 2^-(100 + 12k) of a binary64 and of a midpoint */

/* The exceptions of the strict axiom (in mode): the words of x and y and those of RD(x^y) and
   RU(x^y). */
typedef struct { uint64_t x, y, rd, ru; } exc_t;
static const exc_t IN_EXC[] = {{0, 0, 0, 0}};
static const int NIN_EXC = 0;
static int exc_seen[64];
static uint64_t d2u(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

/* -log2 of the relative distance of the real v (1200 bits) from the nearest multiple of 2^q,
   infinity if it is one. */
static double rel_dist(mpfr_t v, long q, mpfr_t f, mpfr_t t) {
  mpfr_mul_2si(f, v, -q, MPFR_RNDN);
  mpfr_rint(t, f, MPFR_RNDN);
  mpfr_sub(t, f, t, MPFR_RNDN);
  mpfr_abs(t, t, MPFR_RNDN);
  if (mpfr_zero_p(t)) return INFINITY;
  mpfr_mul_2si(t, t, q, MPFR_RNDN);
  mpfr_div(t, t, v, MPFR_RNDN);
  long ex;
  double m = mpfr_get_d_2exp(&ex, t, MPFR_RNDN);
  return -(log2(m) + ex);
}

/* The exponents of the axiom of the correctly rounded pow, and those the lists cover. */
#define NLO (-180)
#define NHI 13113
static int seen[NHI - NLO + 1];
static int cr_dom(double y) {
  return y == floor(y) && ((y >= NLO && y <= -3) || (y >= 4 && y <= NHI));
}

static void check(double x, double y) {
  if (!isfinite(x) || !isfinite(y) || !(x > 0)) return;
  if (!in_mode) {
    if (!cr_dom(y)) return;
    seen[(long)y - NLO] = 1; /* listed, even if x^n is out of range here */
  }
  int be = (int)(((union { double d; unsigned long long u; }){ .d = y }.u >> 52) & 2047);
  if (be < 953 || be > 1086) return;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_set_d(Y, y, MPFR_RNDN);
  /* |y·log2 x| <= 1100, decided at 1200 bits (a margin far beyond any tie at 1100) */
  mpfr_log2(L, X, MPFR_RNDN);
  mpfr_mul(L, L, Y, MPFR_RNDN);
  if (mpfr_cmpabs_ui(L, 1100) > 0) return;
  int inexact = mpfr_pow(V, X, Y, MPFR_RNDN);
  if (in_mode && mpfr_get_exp(V) > 1024) return; /* from 2^1024 on: overflow */
  n++;
  if (in_mode) {
    /* the ulp 2^q: v in [2^E, 2^(E+1)), q = E - 52, at least -1074 (subnormal) */
    long q = mpfr_get_exp(V) - 53;
    if (q < -1074) q = -1074;
    uint64_t rd = d2u(mpfr_get_d(V, MPFR_RNDD)), ru = d2u(mpfr_get_d(V, MPFR_RNDU));
    mpfr_mul_2si(F, V, -q, MPFR_RNDN);
    if (!inexact && mpfr_integer_p(F)) { /* x^y is a binary64 */
      int e2, p2 = frexp(x, &e2) == 0.5, yi = y == floor(y);
      ex_p2 += p2, ex_int += yi, ex_both += p2 && yi;
      if (!p2 && !yi && nexact < 5) printf("exact, x no power of two, y no integer: %a, %a\n", x, y);
      nexact++;
      return;
    }
    double tb = rel_dist(V, q, F, T), tm;
    /* the midpoints are the odd multiples of 2^(q-1) */
    mpfr_mul_2si(F, V, -q, MPFR_RNDN);
    mpfr_frac(F, F, MPFR_RNDN);
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
    mpfr_mul_2si(T, T, q, MPFR_RNDN);
    mpfr_div(T, T, V, MPFR_RNDN);
    long ex;
    double mm = mpfr_get_d_2exp(&ex, T, MPFR_RNDN);
    tm = mpfr_zero_p(T) ? INFINITY : -(log2(mm) + ex);
    for (int k = 0; k < 8; k++) {
      if (tb >= 100 + 12 * k) cnt_in[k]++;
      if (tm >= 100 + 12 * k) cnt_mid[k]++;
    }
    int k = 0;
    while (k < NIN_EXC && !(IN_EXC[k].x == d2u(x) && IN_EXC[k].y == d2u(y))) k++;
    if (k < NIN_EXC) {
      int ok = rd == IN_EXC[k].rd && ru == IN_EXC[k].ru;
      if (!exc_seen[k])
        printf("exception %a, %a: 2^-%.3f, RD 0x%016llx, RU 0x%016llx: %s\n", x, y, tb,
               (unsigned long long)rd, (unsigned long long)ru, ok ? "as stated" : "WRONG");
      exc_seen[k] = 1;
      if (!ok) bad++;
      return;
    }
    if (tb > worst) { worst = tb; worstx = x; worsty = y; }
    if (tb >= bits)
      { bad++; printf("within 2^-%d: %a, %a (2^-%.3f), RD 0x%016llx, RU 0x%016llx\n", bits, x, y, tb,
                      (unsigned long long)rd, (unsigned long long)ru); }
    return;
  }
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
  in_mode = argc > 1 && !strcmp(argv[1], "in");
  argc -= in_mode;
  argv += in_mode;
  if (in_mode && argc == 3) bits = atoi(argv[2]), argc--;
  if (in_mode ? argc != 2 : argc != 3) {
    fprintf(stderr, "usage: %s pow.wc hrcases-powint | %s in pow.wc [BITS]\n", argv[0], argv[0]);
    return 2;
  }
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
  fclose(in);
  long hr = 0;
  if (!in_mode) {
    /* hrcases-powint: "N p04 1.0101...E0 <result> <flag>", x in [1, 2) in binary */
    in = fopen(argv[2], "r");
    if (!in) { perror(argv[2]); return 2; }
    char kind[8], name[16], xs[128];
    while (fgets(line, sizeof line, in)) {
      if (sscanf(line, "%7s %15s %127s", kind, name, xs) != 3) continue;
      if (name[0] != 'p' && name[0] != 'q') continue;
      long k = atol(name + 1);
      if (mpfr_set_str(X, xs, 2, MPFR_RNDN)) { fprintf(stderr, "bad x: %s", line); return 2; }
      hr++;
      check(mpfr_get_d(X, MPFR_RNDN), name[0] == 'p' ? (double)k : -(double)k);
    }
    fclose(in);
    long missing = 0;
    for (long k = NLO; k <= NHI; k++)
      if ((k <= -3 || k >= 4) && !seen[k - NLO]) {
        if (missing++ < 10) printf("no listed case for n = %ld\n", k);
      }
    if (missing) { bad++; printf("%ld exponents of the domain without listed cases\n", missing); }
  }
  if (in_mode) {
    printf("pow: %ld listed pairs, %ld inputs in the domain, %ld of them exact (x a power of two: "
           "%ld, y an integer: %ld, both: %ld)\n", listed, n, nexact, ex_p2, ex_int, ex_both);
    for (int k = 0; k < 8; k++)
      printf("  within 2^-%d·x^y: %ld of a binary64, %ld of a midpoint\n", 100 + 12 * k, cnt_in[k],
             cnt_mid[k]);
    for (int k = 0; k < NIN_EXC; k++)
      if (!exc_seen[k]) { bad++; printf("exception %d: not listed\n", k); }
    printf("closest but the exceptions: %a, %a, 2^-%.3f·x^y\n", worstx, worsty, worst);
    printf("%s: every input but the %d exceptions is farther than 2^-%d·x^y from a binary64, "
           "unless exact\n", bad ? "FAIL" : "OK", NIN_EXC, bits);
    return bad != 0;
  }
  printf("pow: %ld pairs of pow.wc and %ld of hrcases-powint, %ld inputs in the domain, %ld of them "
         "midpoints\n", listed, hr, n, mids);
  printf("closest: %a, %a, 2^-%.3f·x^y\n", worstx, worsty, worst);
  printf("%s: every n of the domain is listed, and every input not a midpoint is farther than "
         "2^-%d·x^n\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
