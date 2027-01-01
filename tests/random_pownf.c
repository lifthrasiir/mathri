/* The pairs and the special results of binary32 pownf, of an int64_t n: on n = 0, zeros, infinities
 * and NaN, those of MPFR's mpfr_pow_sj (C's Annex F, F.10.4.6: pown(x, 0) = 1 even for a NaN). An infinity
 * is also right where a value within 2^p ulp of x^n is beyond the largest finite one.
 *
 * The pairs: random words with small n, with n of 32 and of 64 random bits; x a random word and n
 * aimed at a result anywhere in 2^-152 .. 2^130 (overflow and underflow included); x near +-1
 * with large n, and with 2^24 <= |n| aimed inside the range (pownf_tmd's pairs, and the closest
 * one tools/tmd/tmd_pownf.c found); small integers and powers of two to integer powers (exact results, also
 * subnormal); subnormal x; the special words with the special integers.
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_pownf N THREADS
 * Build: tools/checklib.py (onepass).
 */
#define F32
#define INTARG
#define INF_OK
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static double unif(void) { return unif_in(&st, 0, 1); }
static void check(T x, int64_t y);

/* A random finite nonzero word other than +-1. */
static float rfin(void) {
  for (;;) {
    uint32_t u = (uint32_t)rnd64();
    float x = of_bits(u);
    if (isfinite(x) && x != 0 && fabsf(x) != 1) return x;
  }
}

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y;
  return mpfr_pow_sj(s, x, a->y, r);
}

static int special(const arg_t *a, U *w) {
  (void)w;
  return a->x == 0 || a->y == 0 || isinf(a->x) || isnan(a->x) ? S_RN : S_NONE;
}

static void pairs(long N, const char *file) {
  (void)file;
  for (long i = 0; i < N; i++) {
    uint64_t r = rnd64();
    float x = of_bits((uint32_t)rnd64());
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
    float x = of_bits(bits(1.0f) + k);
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
    float x = of_bits((uint32_t)(rnd64() & 0x807fffffu));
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
    for (unsigned j = 0; j < sizeof sn / sizeof *sn; j++) check(of_bits(sw[i]), sn[j]);
}

#include "onepass_run.h"
