/* A binary64 pown (FN(x, n), n an int64_t) against MPFR's mpfr_pow_sj on random and aimed pairs.

   P >= 0 (pN): within 2^P ulp of x^n, or +-inf where a value within 2^P ulp of x^n is beyond the
   largest finite binary64 (Mathri.Pow.PownSpec64F).
   P < 0 (cr): bit for bit against RN(x^n). A run that fails (only possible for |n| > 2^53)
   reports its arguments and exits.
   Both: n = 0, zeros, infinities and NaN bit for bit against mpfr_pow_sj (C's Annex F, F.10.4.6:
   pown(x, 0) = 1 even for a NaN), any NaN for a NaN.
   With -DMATHRI_TEST_IN (an interval version, mathri_f64_in FN(double, int64_t)): lo = RD(x^n)
   and hi = RU(x^n) bit for bit (Mathri.Pow.PownSpec64In), the special values at both ends. A run
   that fails (only possible for |n| > 2^53) reports its arguments and exits.
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode, Mathri.Dir64N; build
   with -frounding-math): also in RD, RU and RZ, bit for bit against the rounding of that mode
   (tests/dir64.h), the largest finite value toward zero past it; the special results as in RN.

   The pairs: random words with small n, with n of 32 and of 64 random bits; x a random word and n
   aimed at a result anywhere in 2^-1080 .. 2^1030 (overflow and underflow included); x near +-1
   with large n; x = 1 +- k ulp with 2^53 < |n| aimed inside the range (the split n = nh + nl);
   n near +-2^53, where the core changes; small integers and powers of two to integer powers
   (exact results, also subnormal); subnormal x; the special words with the special integers.

   cc -O2 -DFN=mathri_pown_p0 -DP=0 random_pown64.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#include <math.h>
#include <stdint.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef MATHRI_TEST_DIR
#include "dir64.h"
#endif

#ifdef MATHRI_TEST_IN
typedef struct mathri_f64_in { double lo, hi; } mathri_f64_in;
mathri_f64_in FN(double, int64_t);
#else
double FN(double, int64_t);
#endif

static uint64_t b64(double f) { uint64_t u; memcpy(&u, &f, 8); return u; }
static double f64(uint64_t u) { double f; memcpy(&f, &u, 8); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static double unif(void) { return (double)(rnd64() >> 11) * 0x1p-53; }

static mpfr_t mx, mh, mt, mu, mw, md;
static long nbad, ntest;

static __attribute__((unused)) void bad(double x, int64_t n, double got, const char *why) {
  if (nbad++ < 20) printf("BAD %s: x=%a n=%lld got=%a\n", why, x, (long long)n, got);
}

#ifdef MATHRI_TEST_IN
static long nexact;

/* both ends against RD and RU of x^n at 256 bits */
static void check(double x, int64_t n) {
  mathri_f64_in got = FN(x, n);
  ntest++;
  mpfr_set_d(mx, x, MPFR_RNDN);
  int inex = mpfr_pow_sj(md, mx, n, MPFR_RNDD);
  if (mpfr_nan_p(md)) {
    if (!isnan(got.lo) || !isnan(got.hi))
      if (nbad++ < 20)
        printf("BAD nan: x=%a n=%lld got=[%a, %a]\n", x, (long long)n, got.lo, got.hi);
    return;
  }
  double lo = mpfr_get_d(md, MPFR_RNDD), hi = mpfr_get_d(md, MPFR_RNDU);
  if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
  if (lo == hi) nexact++;
  if (b64(got.lo) != b64(lo) || b64(got.hi) != b64(hi))
    if (nbad++ < 20)
      printf("BAD encl: x=%a n=%lld got=[%a, %a] want=[%a, %a]\n", x, (long long)n, got.lo,
             got.hi, lo, hi);
}
#else
static void check(double x, int64_t n) {
#ifdef MATHRI_TEST_DIR
  /* the directed modes first: the specials (as in RN) and the roundings of x^n */
  {
    int db = 0;
    mpfr_set_d(mx, x, MPFR_RNDN);
    int inex = mpfr_pow_sj(md, mx, n, MPFR_RNDD); /* 256 bits, no overflow */
    DIR64_CHECK(md, inex, FN(x, n), db);
    if (db) bad(x, n, NAN, "directed");
  }
#endif
  double got = FN(x, n);
  ntest++;
  mpfr_set_d(mx, x, MPFR_RNDN);
  /* RN(x^n) in binary64: MPFR rounds correctly to 53 bits in the binary64 exponent range */
  mpfr_set_emin(-1073);
  mpfr_set_emax(1024);
  int tern = mpfr_pow_sj(mw, mx, n, MPFR_RNDN);
  mpfr_subnormalize(mw, tern, MPFR_RNDN);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  double want = mpfr_get_d(mw, MPFR_RNDN);
  if (isnan(want)) {
    if (!isnan(got)) bad(x, n, got, "nan");
    return;
  }
  if (x == 0 || n == 0 || isinf(x) || isnan(x)) {
    if (b64(got) != b64(want)) bad(x, n, got, "special");
    return;
  }
#if P < 0
  if (b64(got) != b64(want)) bad(x, n, got, "cr");
#else
  /* 128 bits in MPFR's widest range; beyond it, x^n is +-inf or +-0 there */
  mpfr_pow_sj(mh, mx, n, MPFR_RNDN);
  if (mpfr_inf_p(mh)) {
    if (!isinf(got) || (got < 0) != (mpfr_sgn(mh) < 0)) bad(x, n, got, "huge");
    return;
  }
  if (mpfr_zero_p(mh)) {
    if (fabs(got) > 0x1p-1074) bad(x, n, got, "tiny");
    return;
  }
  /* ulp(h) = 2^max(E - 52, -1074), 2^E <= |h| < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - 52 < -1074 ? -1074 : E - 52;
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  if (isinf(got)) {
    /* max64 < |h| + 2^P ulp(h), the sign of h */
    mpfr_abs(mt, mh, MPFR_RNDN);
    mpfr_add(mt, mt, mu, MPFR_RNDN);
    if ((got < 0) != (mpfr_sgn(mh) < 0) || mpfr_cmp_d(mt, 0x1.fffffffffffffp1023) <= 0)
      bad(x, n, got, "inf");
    return;
  }
  mpfr_set_d(mt, got, MPFR_RNDN);
  mpfr_sub(mt, mt, mh, MPFR_RNDN);
  mpfr_abs(mt, mt, MPFR_RNDN);
  if (isnan(got) || mpfr_cmp(mt, mu) > 0) bad(x, n, got, "ulp");
#endif
}
#endif

/* A random finite nonzero word other than +-1. */
static double rfin(void) {
  for (;;) {
    double x = f64(rnd64());
    if (isfinite(x) && x != 0 && fabs(x) != 1) return x;
  }
}

/* n aimed at x^n = 2^t for t in [-1080, 1030], with a |n| at least 2^53 + 1 where it is smaller. */
static int64_t aim(double L, int big) {
  double t = -1080 + 2110 * unif();
  double r = t / L;
  if (fabs(r) > 0x1p62) r = r < 0 ? -0x1p62 : 0x1p62;
  int64_t n = llround(r);
  if (big && llabs(n) <= 0x20000000000000ll)
    n = n < 0 ? -0x20000000000001ll - (int64_t)(rnd64() % 100000)
              : 0x20000000000001ll + (int64_t)(rnd64() % 100000);
  return n;
}

int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(128, mx, mh, mt, mu, (mpfr_ptr)0);
  mpfr_init2(mw, 53);
  mpfr_init2(md, 256);
  for (long i = 0; i < N; i++) {
    uint64_t r = rnd64();
    double x = f64(rnd64());
    check(x, (int64_t)(r % 2001) - 1000);
    check(x, (int64_t)(int32_t)(uint32_t)r);
    check(x, (int64_t)rnd64());
  }
  /* n aimed at x^n = 2^t */
  for (long i = 0; i < N; i++) {
    double x = rfin();
    int64_t n = aim(log2(fabs(x)), 0);
    check(x, n);
    check(x, n + 1);
    check(x, n - 1);
  }
  /* x near +-1: 1 + k ulp, large n */
  for (long i = 0; i < N; i++) {
    int k = (int)(rnd64() % 64) - 32;
    double x = f64(b64(1.0) + k);
    if (rnd64() & 1) x = -x;
    int64_t n = (int64_t)(rnd64() >> (rnd64() % 64));
    if (rnd64() & 1) n = -n;
    check(x, n);
  }
  /* x = 1 + k 2^-52 or 1 - k 2^-53, k <= 2^20, 2^53 < |n| with x^n inside the range */
  for (long i = 0; i < N; i++) {
    int64_t k = 1 + (int64_t)(rnd64() % (1 << (rnd64() % 21)));
    double x = (rnd64() & 1) ? 1.0 + (double)k * 0x1p-52 : 1.0 - (double)k * 0x1p-53;
    int64_t n = aim(log2(x), 1);
    if (rnd64() & 1) x = -x;
    check(x, n);
    check(x, n + 1);
  }
  /* n near +-2^53, where the core changes */
  for (long i = 0; i < N; i++) {
    double x = rfin();
    int64_t n = 0x20000000000000ll + (int64_t)(rnd64() % 9) - 4;
    if (rnd64() & 1) n = -n;
    check(x, n);
    check(1.0 + (double)(int64_t)(rnd64() % 64 + 1) * 0x1p-52, n);
  }
  /* small integers and powers of two to integer powers */
  for (long i = 0; i < N; i++) {
    int m = (int)(rnd64() % 40) - 20;
    check((double)m, (int64_t)(rnd64() % 64) - 32);
    check(ldexp(1.0, (int)(rnd64() % 2098) - 1074), (int64_t)(rnd64() % 9) - 4);
  }
  /* subnormal x */
  for (long i = 0; i < N; i++) {
    double x = f64(rnd64() & 0x800fffffffffffffu);
    check(x, (int64_t)(rnd64() % 21) - 10);
  }
  /* special words and integers */
  static const uint64_t sw[] = {0, 0x8000000000000000u, 0x7ff0000000000000u, 0xfff0000000000000u,
                                0x7ff8000000000000u, 0xfff8000000000000u, 0x3ff0000000000000u,
                                0xbff0000000000000u, 1, 0x8000000000000001u, 0x7fefffffffffffffu,
                                0xffefffffffffffffu, 0x0010000000000000u, 0x4000000000000000u,
                                0xc000000000000000u, 0x3fe0000000000000u, 0xbfe0000000000000u,
                                0x3ff0000000000001u, 0xbfefffffffffffffu};
  static const int64_t sn[] = {0, 1, -1, 2, -2, 3, -3, 1023, 1024, -1074, -1075,
                                 0x20000000000000, 0x20000000000001, -0x20000000000001,
                                 0x7fffffffffffffff, -0x7fffffffffffffff - 1};
  for (unsigned i = 0; i < sizeof sw / sizeof *sw; i++)
    for (unsigned j = 0; j < sizeof sn / sizeof *sn; j++) check(f64(sw[i]), sn[j]);
  printf("%s: %ld pairs, %ld bad\n", "pown", ntest, nbad);
  return nbad != 0;
}
