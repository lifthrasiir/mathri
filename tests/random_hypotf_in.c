/* The binary32 hypot interval version (FN, mathri_f32_in FN(float, float)) against MPFR on random
   and hard pairs.

   For finite x, y: lo = RD(h) and hi = RU(h), h = sqrt(x^2 + y^2), bit for bit: so lo == hi exactly
   when h is a binary32, and [largest finite, +inf] above it (Mathri.Hypot.HypotSpec32In promises
   an enclosure with no binary32 strictly inside; this program also finds every exact case).
   [+inf, +inf] on an infinite input (even with a NaN), else [NaN, NaN] on a NaN, [+0, +0] on two
   zeros.

   The pairs: random words; close exponents; y near sqrt(c^2 - x^2) for a binary32 c (the hard
   cases of directed rounding); exact results from Pythagorean triples and their neighbours, in the
   normal and the subnormal range; y much smaller than x; near the overflow threshold; subnormals;
   the special words.

   cc -O2 -DFN=mathri_hypotf_in random_hypotf_in.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct mathri_f32_in { float lo, hi; } mathri_f32_in;
mathri_f32_in FN(float, float);

static uint32_t b32(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float f32(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

static mpfr_t mx, my, mh;
static long nbad, ntest, nexact;

static void bad(float x, float y, mathri_f32_in got, const char *why) {
  if (nbad++ < 20)
    printf("BAD %s: x=%a y=%a got=[%a, %a]\n", why, (double)x, (double)y, (double)got.lo,
           (double)got.hi);
}

static void check(float x, float y) {
  mathri_f32_in got = FN(x, y);
  ntest++;
  uint32_t ax = b32(x) & 0x7fffffff, ay = b32(y) & 0x7fffffff;
  if (ax == 0x7f800000 || ay == 0x7f800000) {
    if (b32(got.lo) != 0x7f800000 || b32(got.hi) != 0x7f800000) bad(x, y, got, "inf");
    return;
  }
  if (ax > 0x7f800000 || ay > 0x7f800000) {
    if (!isnan(got.lo) || !isnan(got.hi)) bad(x, y, got, "nan");
    return;
  }
  if (ax == 0 && ay == 0) {
    if (b32(got.lo) != 0 || b32(got.hi) != 0) bad(x, y, got, "zero");
    return;
  }
  mpfr_set_flt(mx, x, MPFR_RNDN);
  mpfr_set_flt(my, y, MPFR_RNDN);
  /* mh = RD(h) at 400 bits, h - mh below 2^-399 mh: every binary32 at most h is at most mh, but h
     may exceed mh by too little for 400 bits (y tiny beside x), so the inexact flag says h > mh */
  int inex = mpfr_hypot(mh, mx, my, MPFR_RNDD);
  /* mpfr_get_flt rounds with the binary32 subnormals; RD gives the largest finite value above it */
  float lo = mpfr_get_flt(mh, MPFR_RNDD), hi = mpfr_get_flt(mh, MPFR_RNDU);
  if (inex != 0 && lo == hi) hi = nextafterf(hi, INFINITY);
  if (lo == hi) nexact++;
  if (b32(got.lo) != b32(lo) || b32(got.hi) != b32(hi)) bad(x, y, got, "encl");
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(400, mx, my, mh, (mpfr_ptr)0);
  for (long i = 0; i < n; i++) check(f32((uint32_t)rnd64()), f32((uint32_t)rnd64()));
  /* close exponents */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)rnd64() & 0x7fffffff;
    uint32_t b = (a & 0x7f800000) + ((uint32_t)rnd64() & 0x01ffffff) - 0x00800000;
    check(f32(a), f32(b & 0x7fffffff));
  }
  /* near binary32 values: x random, c a binary32, y about sqrt(c^2 - x^2) */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 280) - 150;
    double X = ldexp((double)(rnd64() % (1u << 24)), e - 24);
    double c = ldexp((double)((rnd64() % (1u << 23)) | (1u << 23)), e - 23 + (int)(rnd64() % 3));
    double Y2 = c * c - X * X;
    if (Y2 <= 0) continue;
    float y0 = (float)sqrt(Y2);
    for (int k = -2; k <= 2; k++) {
      float y = f32(b32(y0) + k);
      check((float)X, y);
      check(y, -(float)X);
    }
  }
  /* exact results: Pythagorean triples a^2 + b^2 = c^2 with c below 2^24, and their neighbours */
  for (long i = 0; i < n; i++) {
    uint64_t p = 2 + rnd64() % 2895, q = 1 + rnd64() % (p - 1);
    uint64_t a = p * p - q * q, b = 2 * p * q, c = p * p + q * q;
    if (c >= (1u << 24)) continue;
    int e = (int)(rnd64() % 270) - 149;
    float x = (float)ldexp((double)a, e), y = (float)ldexp((double)b, e);
    check(x, y);
    check(-y, x);
    check(f32(b32(x) + 1), y);
    check(x, f32(b32(y) - 1));
  }
  /* exact subnormal results */
  for (uint32_t p = 2; p < 64; p++)
    for (uint32_t q = 1; q < p; q++) {
      uint32_t a = p * p - q * q, b = 2 * p * q;
      for (uint32_t k = 1; k * (p * p + q * q) < (1u << 23); k *= 3) check(f32(k * a), f32(k * b));
    }
  /* y much smaller than x, aimed at a binary32 x + k ulp(x) */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 270) - 150;
    uint32_t xi = (uint32_t)(rnd64() % (1u << 23)) | (1u << 23);
    double X = ldexp((double)xi, e);
    int k = 1 + (int)(rnd64() % 64);
    long double c = (long double)X + (long double)k * ldexpl(1.0L, e);
    long double Y2 = c * c - (long double)X * X;
    float y0 = (float)sqrtl(Y2);
    for (int j = -3; j <= 3; j++) check((float)X, f32(b32(y0) + j));
    check((float)X, f32(1));
  }
  /* the overflow threshold and subnormals */
  for (long i = 0; i < n; i++) {
    uint32_t a = 0x7f000000 + ((uint32_t)rnd64() & 0x007fffff);
    check(f32(a), f32(a - ((uint32_t)rnd64() & 0x00ffffff)));
    check(f32((uint32_t)rnd64() & 0x00ffffff), f32((uint32_t)rnd64() & 0x00ffffff));
  }
  static const uint32_t sp[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000,
                                0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000,
                                0xffc00000, 0x7f800001, 0x7fbfffff, 0x40400000, 0x40800000};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(f32(sp[i]), f32(sp[j]));
  printf("%ld tests (%ld exact), %ld bad\n", ntest, nexact, nbad);
  return nbad != 0 || nexact == 0;
}
