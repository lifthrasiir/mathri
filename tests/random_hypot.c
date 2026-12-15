/* A binary64 hypot (FN) against MPFR on random and hard pairs.

   P < 0 (cr): bit for bit against RN(sqrt(x^2 + y^2)), +inf from the overflow threshold up.
   P >= 0 (pN): within 2^P ulp of sqrt(x^2 + y^2), or +inf where that bound passes the largest
   finite value (Mathri.Hypot.HypotSpec64).
   Both: +inf on an infinite input (even with a NaN), else NaN on a NaN, +0 on two zeros.
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode, Mathri.Dir64Of2; build
   with -frounding-math): also in RD, RU and RZ, bit for bit against the rounding of that mode
   (tests/dir64.h), the largest finite value toward zero past it; the special results as in RN.

   The pairs: random words; close exponents; y near sqrt(m^2 - x^2) for a binary64 midpoint or
   value m (the hard cases of rounding to nearest and of the directed roundings); exact midpoints
   from Pythagorean triples; y much smaller than x, aimed at a midpoint m = x + (k + 1/2) ulp(x) or a
   value x + k ulp(x); near the overflow threshold; subnormals; exponent
   gaps around the clamp; the special words.

   cc -O2 -DFN=mathri_impl_hypot_cr -DP=-1 random_hypot.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef MATHRI_TEST_DIR
#include "dir64.h"
#endif

double FN(double, double);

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
static long nbad, ntest;

static void bad(double x, double y, double got, const char *why) {
  if (nbad++ < 20) printf("BAD %s: x=%a y=%a got=%a\n", why, x, y, got);
}

static void check(double x, double y) {
#ifdef MATHRI_TEST_DIR
  /* the directed modes first: the specials (as in RN) and the roundings of sqrt(x^2 + y^2) */
  {
    int db = 0;
    mpfr_set_d(mx, x, MPFR_RNDN);
    mpfr_set_d(my, y, MPFR_RNDN);
    int inex = mpfr_hypot(mh, mx, my, MPFR_RNDD); /* +inf on an infinite input, NaN on a NaN */
    DIR64_CHECK(mh, inex, FN(x, y), db);
    if (db) bad(x, y, NAN, "directed");
  }
#endif
  double got = FN(x, y);
  ntest++;
  uint64_t ax = b64(x) & 0x7fffffffffffffffu, ay = b64(y) & 0x7fffffffffffffffu;
  if (ax == 0x7ff0000000000000u || ay == 0x7ff0000000000000u) {
    if (b64(got) != 0x7ff0000000000000u) bad(x, y, got, "inf");
    return;
  }
  if (ax > 0x7ff0000000000000u || ay > 0x7ff0000000000000u) {
    if (!isnan(got)) bad(x, y, got, "nan");
    return;
  }
  if (ax == 0 && ay == 0) {
    if (b64(got) != 0) bad(x, y, got, "zero");
    return;
  }
  mpfr_set_d(mx, x, MPFR_RNDN);
  mpfr_set_d(my, y, MPFR_RNDN);
  mpfr_hypot(mh, mx, my, MPFR_RNDN); /* 400 bits: exact enough for every decision below */
#if P < 0
  double want = mpfr_get_d(mh, MPFR_RNDN); /* +inf from the threshold up */
  if (b64(got) != b64(want)) bad(x, y, got, "cr");
#else
  /* ulp(h) = 2^max(E - 52, -1074), 2^E <= h < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - 52 < -1074 ? -1074 : E - 52;
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  if (isinf(got)) {
    /* allowed where h + 2^P ulp(h) > 2^1024 - 2^971 */
    mpfr_add(mt, mh, mu, MPFR_RNDN);
    mpfr_set_ui_2exp(mx, 1, 1024, MPFR_RNDN);
    mpfr_set_ui_2exp(my, 1, 971, MPFR_RNDN);
    mpfr_sub(mx, mx, my, MPFR_RNDN);
    if (b64(got) != 0x7ff0000000000000u || mpfr_cmp(mt, mx) <= 0) bad(x, y, got, "ovf");
  } else {
    mpfr_set_d(mt, got, MPFR_RNDN);
    mpfr_sub(mt, mt, mh, MPFR_RNDN);
    mpfr_abs(mt, mt, MPFR_RNDN);
    if (isnan(got) || mpfr_cmp(mt, mu) > 0) bad(x, y, got, "ulp");
  }
#endif
}

/* y with x^2 + y^2 close to (c2p1·2^e)^2 / 4: the square of a midpoint (c2p1 odd) or a value (even). */
static double y_for(double X, uint64_t c2p1, int e) {
  mpfr_set_ui(mt, c2p1, MPFR_RNDN);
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
  /* near midpoints m = (2c + 1)·2^(f - 53), comparable sizes */
  for (long i = 0; i < 2 * n; i++) {
    int e = (int)(rnd64() % 2000) - 1000;
    uint64_t xi = (rnd64() % (1ull << 52)) | (1ull << 52);
    double X = ldexp((double)xi, e - 52);
    uint64_t ci = (rnd64() % (1ull << 52)) | (1ull << 52);
    int f = e + (int)(rnd64() % 2);
    double y0 = y_for(X, 2 * ci + (i & 1), f - 52); /* a midpoint or a value */
    if (y0 <= 0 || y0 > X) continue;
    for (int k = -2; k <= 2; k++) {
      double y = f64(b64(y0) + k);
      check(X, y);
      check(-y, X);
    }
  }
  /* y much smaller than x, aimed at m = X + (k + 1/2) ulp(X) */
  for (long i = 0; i < 2 * n; i++) {
    int e = (int)(rnd64() % 2000) - 1000;
    uint64_t xi = (rnd64() % (1ull << 52)) | (1ull << 52);
    double X = ldexp((double)xi, e - 52);
    uint64_t k = rnd64() & 1 ? rnd64() % 4 : rnd64() % 64;
    double y0 = y_for(X, 2 * (xi + k) + (i & 1), e - 52); /* a midpoint or a value */
    if (y0 <= 0) continue;
    for (int j = -3; j <= 3; j++) check(X, f64(b64(y0) + j));
  }
  /* exact midpoints: a^2 + b^2 = c^2, c odd in [2^53, 2^54), a, b < 2^53 */
  long ntri = 0;
  for (long i = 0; i < 50 * n && ntri < n; i++) {
    uint64_t p = 67108864 + rnd64() % 67108864, q = 1 + rnd64() % (p - 1);
    if (((p ^ q) & 1) == 0) continue;
    uint64_t a = p * p - q * q, b = 2 * p * q, c = p * p + q * q;
    if (a >= (1ull << 53) || b >= (1ull << 53) || c < (1ull << 53) || c >= (1ull << 54)) continue;
    ntri++;
    int e = (int)(rnd64() % 2000) - 1000;
    double x = ldexp((double)a, e), y = ldexp((double)b, e);
    check(x, y);
    check(f64(b64(x) + 1), y);
    check(x, f64(b64(y) - 1));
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
                                0x7ff0000000000001u, 0x7ff7ffffffffffffu};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(f64(sp[i]), f64(sp[j]));
  printf("%ld tests, %ld bad\n", ntest, nbad);
  return nbad != 0;
}
