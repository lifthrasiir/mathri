/* A binary32 pown (FN(x, n), n a long long) against MPFR's mpfr_pow_sj on random and aimed pairs.

   P < 0 (cr): bit for bit against RN(x^n).
   With -DMATHRI_TEST_IN (an interval version, mathri_f32_in FN(float, long long)): lo = RD(x^n)
   and hi = RU(x^n) bit for bit (Mathri.Pow.F32.IN.Inst), the special values at both ends, any NaN
   for a NaN.
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode; build with
   -frounding-math): also in RD, RU and RZ, bit for bit against x^n rounded in that mode by MPFR
   (the largest finite value toward zero past it, any NaN for a NaN).
   P >= 0 (pN): within 2^P ulp of x^n, or +-inf where a value within 2^P ulp of x^n is beyond the
   largest finite binary32 (Mathri.Pow.PownSpec32).
   Both: n = 0, zeros, infinities and NaN bit for bit against mpfr_pow_sj (C's Annex F, F.10.4.6:
   pown(x, 0) = 1 even for a NaN), any NaN for a NaN.

   The pairs: random words with small n, with n of 32 and of 64 random bits; x a random word and n
   aimed at a result anywhere in 2^-152 .. 2^130 (overflow and underflow included); x near +-1
   with large n, and with 2^24 <= |n| aimed inside the range (pownf_tmd's pairs, and the closest
   one tools/tmd_pownf.c found); small integers and powers of two to integer powers (exact results, also
   subnormal); subnormal x; the special words with the special integers.

   cc -O2 -DFN=mathri_pownf_p0 -DP=0 random_pownf.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef MATHRI_TEST_IN
typedef struct mathri_f32_in { float lo, hi; } mathri_f32_in;
mathri_f32_in FN(float, long long);
#else
float FN(float, long long);
#endif

static uint32_t b32(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float f32(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static double unif(void) { return (double)(rnd64() >> 11) * 0x1p-53; }

static mpfr_t mx, mh, mt, mu, mw;
static long nbad, ntest;

static __attribute__((unused)) void bad(float x, long long n, float got, const char *why) {
  if (nbad++ < 20) printf("BAD %s: x=%a n=%lld got=%a\n", why, (double)x, n, (double)got);
}

#ifdef MATHRI_TEST_DIR
static const int dmodes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t drnd[3] = {MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *dname[3] = {"RD", "RU", "RZ"};

/* FN in the directed mode k, against MPFR's x^n rounded in that mode. */
static void check_dir(float x, long long n) {
  for (int k = 0; k < 3; k++) {
    fesetround(dmodes[k]);
    float got = FN(x, n);
    fesetround(FE_TONEAREST);
    mpfr_set_emin(-148);
    mpfr_set_emax(128);
    int tern = mpfr_pow_sj(mw, mx, n, drnd[k]);
    mpfr_subnormalize(mw, tern, drnd[k]);
    mpfr_set_emin(mpfr_get_emin_min());
    mpfr_set_emax(mpfr_get_emax_max());
    float want = mpfr_get_flt(mw, drnd[k]);
    if (isnan(want) ? !isnan(got) : b32(got) != b32(want)) bad(x, n, got, dname[k]);
  }
}
#endif

#ifdef MATHRI_TEST_IN
/* x^n rounded in mode r to binary32 (24 bits in the binary32 exponent range) */
static float rnd32(long long n, mpfr_rnd_t r) {
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  int tern = mpfr_pow_sj(mw, mx, n, r);
  mpfr_subnormalize(mw, tern, r);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  return mpfr_get_flt(mw, r);
}

/* both ends against RD and RU of x^n: lo == hi exactly when it is a binary32 */
static void check(float x, long long n) {
  mathri_f32_in got = FN(x, n);
  ntest++;
  mpfr_set_flt(mx, x, MPFR_RNDN);
  float lo = rnd32(n, MPFR_RNDD), hi = rnd32(n, MPFR_RNDU);
  if (isnan(lo)) {
    if (!isnan(got.lo) || !isnan(got.hi))
      if (nbad++ < 20)
        printf("BAD nan: x=%a n=%lld got=[%a, %a]\n", (double)x, n, (double)got.lo, (double)got.hi);
    return;
  }
  if (b32(got.lo) != b32(lo) || b32(got.hi) != b32(hi))
    if (nbad++ < 20)
      printf("BAD encl: x=%a n=%lld got=[%a, %a] want=[%a, %a]\n", (double)x, n, (double)got.lo,
             (double)got.hi, (double)lo, (double)hi);
}
#else
static void check(float x, long long n) {
  float got = FN(x, n);
  ntest++;
  mpfr_set_flt(mx, x, MPFR_RNDN);
  /* RN(x^n) in binary32: MPFR rounds correctly to 24 bits in the binary32 exponent range */
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  int tern = mpfr_pow_sj(mw, mx, n, MPFR_RNDN);
  mpfr_subnormalize(mw, tern, MPFR_RNDN);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  float want = mpfr_get_flt(mw, MPFR_RNDN);
  if (isnan(want)) {
    if (!isnan(got)) bad(x, n, got, "nan");
#if defined(MATHRI_TEST_DIR) && P < 0
    check_dir(x, n);
#endif
    return;
  }
#if P < 0
  if (b32(got) != b32(want)) bad(x, n, got, "cr");
#ifdef MATHRI_TEST_DIR
  check_dir(x, n);
#endif
#else
  if (x == 0 || n == 0 || isinf(x) || isnan(x)) {
    if (b32(got) != b32(want)) bad(x, n, got, "special");
    return;
  }
  /* 64 bits in MPFR's widest range; beyond it, x^n is +-inf or +-0 there */
  mpfr_pow_sj(mh, mx, n, MPFR_RNDN);
  if (mpfr_inf_p(mh)) {
    if (!isinf(got) || (got < 0) != (mpfr_sgn(mh) < 0)) bad(x, n, got, "huge");
    return;
  }
  if (mpfr_zero_p(mh)) {
    if (fabsf(got) > 0x1p-149f) bad(x, n, got, "tiny");
    return;
  }
  /* ulp(h) = 2^max(E - 23, -149), 2^E <= |h| < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - 23 < -149 ? -149 : E - 23;
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  if (isinf(got)) {
    /* max32 < |h| + 2^P ulp(h), the sign of h */
    mpfr_abs(mt, mh, MPFR_RNDN);
    mpfr_add(mt, mt, mu, MPFR_RNDN);
    if ((got < 0) != (mpfr_sgn(mh) < 0) || mpfr_cmp_d(mt, 0x1.fffffep127) <= 0)
      bad(x, n, got, "inf");
    return;
  }
  mpfr_set_flt(mt, got, MPFR_RNDN);
  mpfr_sub(mt, mt, mh, MPFR_RNDN);
  mpfr_abs(mt, mt, MPFR_RNDN);
  if (isnan(got) || mpfr_cmp(mt, mu) > 0) bad(x, n, got, "ulp");
#endif
}
#endif

/* A random finite nonzero word other than +-1. */
static float rfin(void) {
  for (;;) {
    uint32_t u = (uint32_t)rnd64();
    float x = f32(u);
    if (isfinite(x) && x != 0 && fabsf(x) != 1) return x;
  }
}

int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(64, mx, mh, mt, mu, (mpfr_ptr)0);
  mpfr_init2(mw, 24);
  for (long i = 0; i < N; i++) {
    uint64_t r = rnd64();
    float x = f32((uint32_t)rnd64());
    check(x, (long long)(r % 601) - 300);
    check(x, (long long)(int32_t)(uint32_t)r);
    check(x, (long long)rnd64());
  }
  /* n aimed at x^n = 2^t, t in [-152, 130], and its neighbours */
  for (long i = 0; i < N; i++) {
    float x = rfin();
    double t = -152 + 282 * unif();
    long long n = llround(t / log2(fabs((double)x)));
    check(x, n);
    check(x, n + 1);
    check(x, n - 1);
  }
  /* x near +-1: 1 + k ulp, large n */
  for (long i = 0; i < N; i++) {
    int k = (int)(rnd64() % 64) - 32;
    float x = f32(b32(1.0f) + k);
    if (rnd64() & 1) x = -x;
    long long n = (long long)(rnd64() >> (rnd64() % 64));
    if (rnd64() & 1) n = -n;
    check(x, n);
  }
  /* x = 1 + k 2^-23 or 1 - k 2^-24, k <= 160, 2^24 <= |n| with x^n in 2^-152 .. 2^129 */
  for (long i = 0; i < N; i++) {
    int k = 1 + (int)(rnd64() % 160);
    float x = (rnd64() & 1) ? 1.0f + (float)k * 0x1p-23f : 1.0f - (float)k * 0x1p-24f;
    double L = log2((double)x), t = -152 + 281 * unif();
    long long n = llround(t / L);
    if (llabs(n) < 0x1000000) n = n < 0 ? -0x1000000 - (long long)(rnd64() % 1000) : 0x1000000 + (long long)(rnd64() % 1000);
    if (rnd64() & 1) x = -x;
    check(x, n);
    check(x, n + 1);
  }
  check(0x1.00001p+0f, 19339151);
  check(-0x1.00001p+0f, 19339151);
  /* small integers and powers of two to integer powers */
  for (long i = 0; i < N; i++) {
    int m = (int)(rnd64() % 40) - 20;
    check((float)m, (long long)(rnd64() % 64) - 32);
    check(ldexpf(1.0f, (int)(rnd64() % 277) - 149), (long long)(rnd64() % 9) - 4);
  }
  /* subnormal x */
  for (long i = 0; i < N; i++) {
    float x = f32((uint32_t)(rnd64() & 0x807fffffu));
    check(x, (long long)(rnd64() % 21) - 10);
  }
  /* special words and integers */
  static const uint32_t sw[] = {0, 0x80000000u, 0x7f800000u, 0xff800000u, 0x7fc00000u,
                                0xffc00000u, 0x3f800000u, 0xbf800000u, 1, 0x80000001u,
                                0x7f7fffffu, 0xff7fffffu, 0x00800000u, 0x40000000u, 0xc0000000u,
                                0x3f000000u, 0xbf000000u};
  static const long long sn[] = {0, 1, -1, 2, -2, 3, -3, 127, 128, -149, -150, 0x1000001,
                                 0x20000000000001, 0x7fffffffffffffff, -0x7fffffffffffffff - 1};
  for (unsigned i = 0; i < sizeof sw / sizeof *sw; i++)
    for (unsigned j = 0; j < sizeof sn / sizeof *sn; j++) check(f32(sw[i]), sn[j]);
  printf("%s: %ld pairs, %ld bad\n", "pownf", ntest, nbad);
  return nbad != 0;
}
