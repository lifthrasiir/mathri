/* The binary64 hypot interval version (FN, mathri_f64_in FN(double, double)) against MPFR on
   random and hard pairs.

   For finite x, y: lo = RD(h) and hi = RU(h), h = sqrt(x^2 + y^2), bit for bit: so lo == hi exactly
   when h is a binary64, and [largest finite, +inf] above it (Mathri.Hypot.HypotSpec64In promises
   an enclosure with no binary64 strictly inside; this program also finds every exact case).
   [+inf, +inf] on an infinite input (even with a NaN), else [NaN, NaN] on a NaN, [+0, +0] on two
   zeros.

   The pairs: random words; close exponents; y near sqrt(c^2 - x^2) for a binary64 c (the hard
   cases of directed rounding) and for a midpoint; exact results from Pythagorean triples and their
   neighbours, in the normal and the subnormal range; y much smaller than x; near the overflow
   threshold; subnormals; exponent gaps around the clamp; the special words.

   cc -O2 -DFN=mathri_hypot_in random_hypot_in.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct mathri_f64_in { double lo, hi; } mathri_f64_in;
mathri_f64_in FN(double, double);

static uint64_t b64(double f) { uint64_t u; memcpy(&u, &f, 8); return u; }
static double f64(uint64_t u) { double f; memcpy(&f, &u, 8); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

static mpfr_t mx, my, mh, mt, mu;
static long nbad, ntest, nexact;

static void bad(double x, double y, mathri_f64_in got, const char *why) {
  if (nbad++ < 20) printf("BAD %s: x=%a y=%a got=[%a, %a]\n", why, x, y, got.lo, got.hi);
}

static void check(double x, double y) {
  mathri_f64_in got = FN(x, y);
  ntest++;
  uint64_t ax = b64(x) & 0x7fffffffffffffffu, ay = b64(y) & 0x7fffffffffffffffu;
  if (ax == 0x7ff0000000000000u || ay == 0x7ff0000000000000u) {
    if (b64(got.lo) != 0x7ff0000000000000u || b64(got.hi) != 0x7ff0000000000000u)
      bad(x, y, got, "inf");
    return;
  }
  if (ax > 0x7ff0000000000000u || ay > 0x7ff0000000000000u) {
    if (!isnan(got.lo) || !isnan(got.hi)) bad(x, y, got, "nan");
    return;
  }
  if (ax == 0 && ay == 0) {
    if (b64(got.lo) != 0 || b64(got.hi) != 0) bad(x, y, got, "zero");
    return;
  }
  mpfr_set_d(mx, x, MPFR_RNDN);
  mpfr_set_d(my, y, MPFR_RNDN);
  /* mh = RD(h) at 400 bits; the inexact flag says h > mh (y tiny beside x) */
  int inex = mpfr_hypot(mh, mx, my, MPFR_RNDD);
  /* RD past the largest finite value gives it, RU gives +inf */
  double lo = mpfr_get_d(mh, MPFR_RNDD), hi = mpfr_get_d(mh, MPFR_RNDU);
  if (inex != 0 && lo == hi) hi = nextafter(hi, INFINITY);
  if (lo == hi) nexact++;
  if (b64(got.lo) != b64(lo) || b64(got.hi) != b64(hi)) bad(x, y, got, "encl");
}

/* y with x^2 + y^2 close to (k·2^e)^2 / 4: k = 2c gives the binary64 c·2^e, k odd a midpoint. */
static double y_for(double X, uint64_t k, int e) {
  mpfr_set_ui(mt, k, MPFR_RNDN);
  mpfr_mul_2si(mt, mt, e - 1, MPFR_RNDN);
  mpfr_sqr(mt, mt, MPFR_RNDN);
  mpfr_set_d(mu, X, MPFR_RNDN);
  mpfr_sqr(mu, mu, MPFR_RNDN);
  mpfr_sub(mt, mt, mu, MPFR_RNDN);
  if (mpfr_sgn(mt) <= 0) return -1;
  mpfr_sqrt(mt, mt, MPFR_RNDN);
  return mpfr_get_d(mt, MPFR_RNDN);
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(400, mx, my, mh, mt, mu, (mpfr_ptr)0);
  for (long i = 0; i < n; i++) check(f64(rnd64()), f64(rnd64()));
  /* close exponents */
  for (long i = 0; i < n; i++) {
    uint64_t a = rnd64() & 0x7fffffffffffffffu;
    uint64_t b = (a & 0x7ff0000000000000u) + (rnd64() & 0x003fffffffffffffu) - 0x0010000000000000u;
    check(f64(a), f64(b & 0x7fffffffffffffffu));
  }
  /* near binary64 values c·2^(f - 52) (k = 2c) and midpoints (k = 2c + 1), comparable sizes */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 2100) - 1070;
    uint64_t xi = (rnd64() % (1ull << 52)) | (1ull << 52);
    double X = ldexp((double)xi, e - 52);
    uint64_t ci = (rnd64() % (1ull << 52)) | (1ull << 52);
    int f = e + (int)(rnd64() % 2);
    double y0 = y_for(X, 2 * ci + (i & 1), f - 52);
    if (y0 <= 0 || y0 > X) continue;
    for (int k = -2; k <= 2; k++) {
      double y = f64(b64(y0) + k);
      check(X, y);
      check(-y, X);
    }
  }
  /* y much smaller than x, aimed at X + k ulp(X) or X + (k + 1/2) ulp(X) */
  for (long i = 0; i < 2 * n; i++) {
    int e = (int)(rnd64() % 2100) - 1070;
    uint64_t xi = (rnd64() % (1ull << 52)) | (1ull << 52);
    double X = ldexp((double)xi, e - 52);
    uint64_t k = rnd64() & 1 ? 1 + rnd64() % 4 : 1 + rnd64() % 64;
    double y0 = y_for(X, 2 * (xi + k) + (i & 1), e - 52);
    if (y0 <= 0) continue;
    for (int j = -3; j <= 3; j++) check(X, f64(b64(y0) + j));
    check(X, f64(1));
  }
  /* exact results: a^2 + b^2 = c^2 with c < 2^53, and their neighbours */
  for (long i = 0; i < n; i++) {
    uint64_t p = 2 + rnd64() % 67108862, q = 1 + rnd64() % (p - 1);
    uint64_t a = p * p - q * q, b = 2 * p * q, c = p * p + q * q;
    if (c >= (1ull << 53)) continue;
    int e = (int)(rnd64() % 2100) - 1074;
    double x = ldexp((double)a, e), y = ldexp((double)b, e);
    check(x, y);
    check(-y, x);
    check(f64(b64(x) + 1), y);
    check(x, f64(b64(y) - 1));
  }
  /* exact subnormal results */
  for (uint64_t p = 2; p < 2048; p += 1 + p / 64)
    for (uint64_t q = 1; q < p; q += 1 + q / 16) {
      uint64_t a = p * p - q * q, b = 2 * p * q;
      for (uint64_t k = 1; k * (p * p + q * q) < (1ull << 52); k *= 3) {
        check(f64(k * a), f64(k * b));
        check(f64(k * a + 1), f64(k * b));
      }
    }
  /* the overflow threshold, subnormals, and exponent gaps around the clamp */
  for (long i = 0; i < n; i++) {
    uint64_t a = 0x7fe0000000000000u + (rnd64() & 0x000fffffffffffffu);
    check(f64(a), f64(a - (rnd64() & 0x003fffffffffffffu)));
    check(f64(rnd64() & 0x001fffffffffffffu), f64(rnd64() & 0x001fffffffffffffu));
    check(f64(rnd64() & 0x000fffffffffffffu), f64(rnd64() & 0x000fffffffffffffu));
    uint64_t g = rnd64() % 80, w = rnd64() & 0x7fffffffffffffffu;
    check(f64(w), f64(w > (g << 52) ? w - (g << 52) : w >> g));
  }
  static const uint64_t sp[] = {0, 0x8000000000000000u, 1, 0x8000000000000001u,
                                0x000fffffffffffffu, 0x0010000000000000u, 0x3ff0000000000000u,
                                0x7fefffffffffffffu, 0xffefffffffffffffu, 0x7ff0000000000000u,
                                0xfff0000000000000u, 0x7ff8000000000000u, 0xfff8000000000000u,
                                0x7ff0000000000001u, 0x7ff7ffffffffffffu, 0x4008000000000000u,
                                0x4010000000000000u};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(f64(sp[i]), f64(sp[j]));
  printf("%ld tests (%ld exact), %ld bad\n", ntest, nexact, nbad);
  return nbad != 0 || nexact == 0;
}
