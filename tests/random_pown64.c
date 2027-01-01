/* The pairs and the special results of binary64 pown, of an int64_t n: on n = 0, zeros, infinities
 * and NaN, those of MPFR's mpfr_pow_sj (C's Annex F, F.10.4.6: pown(x, 0) = 1 even for a NaN). An infinity
 * is also right where a value within 2^p ulp of x^n is beyond the largest finite one.
 *
 * The pairs: random words with small n, with n of 32 and of 64 random bits; x a random word and n
 * aimed at a result anywhere in 2^-1080 .. 2^1030 (overflow and underflow included); x near +-1
 * with large n; x = 1 +- k ulp with 2^53 < |n| aimed inside the range (the split n = nh + nl);
 * n near +-2^53, where the core changes; small integers and powers of two to integer powers
 * (exact results, also subnormal); subnormal x; the special words with the special integers.
 * With a file: every pair "x n" of it, with x and -x (pown.wc, the hard cases for |n| > 2^53 that
 * tools/tmd/tmd_pown64.c names).
 *
 * Every program of the function runs on every pair, in each mode it is tested in, against one
 * computation of the reference: tests/onepass_run.h, which also says what a result must be.
 *
 * Usage: random_pown64 N THREADS [FILE]
 * Build: tools/checklib.py (onepass).
 */
#define INTARG
#define INF_OK
#include "onepass.h"

/* The pairs come from one thread. */
static uint64_t st = 12345;
static uint64_t rnd64(void) { return next(&st); }
static double unif(void) { return unif_in(&st, 0, 1); }
static void check(T x, int64_t y);

/* A random finite nonzero word other than +-1. */
static double rfin(void) {
  for (;;) {
    double x = of_bits(rnd64());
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

static int reference(mpfr_t s, mpfr_t x, mpfr_t y, const arg_t *a, mpfr_rnd_t r) {
  (void)y;
  return mpfr_pow_sj(s, x, a->y, r);
}

static int special(const arg_t *a, U *w) {
  (void)w;
  return a->x == 0 || a->y == 0 || isinf(a->x) || isnan(a->x) ? S_RN : S_NONE;
}

static void pairs(long N, const char *file) {
  for (long i = 0; i < N; i++) {
    uint64_t r = rnd64();
    double x = of_bits(rnd64());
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
    double x = of_bits(bits(1.0) + k);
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
    double x = of_bits(rnd64() & 0x800fffffffffffffu);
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
    for (unsigned j = 0; j < sizeof sn / sizeof *sn; j++) check(of_bits(sw[i]), sn[j]);
  if (file) {
    FILE *in = fopen(file, "r");
    if (!in) { perror(file); exit(2); }
    char line[256];
    long lines = 0;
    while (fgets(line, sizeof line, in)) {
      if (line[0] == '#') continue;
      char *e1, *e2;
      double x = strtod(line, &e1);
      int64_t n = strtoll(e1, &e2, 10);
      if (e1 == line || e2 == e1) continue;
      lines++;
      check(x, n);
      check(-x, n);
    }
    fclose(in);
    printf("%ld pairs of the file\n", lines);
  }
}

#include "onepass_run.h"
