/* A binary32 hypot (FN) against MPFR on random and hard pairs.

   P < 0 (cr): bit for bit against RN(sqrt(x^2 + y^2)), +inf from the overflow threshold up.
   P >= 0 (pN): within 2^P ulp of sqrt(x^2 + y^2), or +inf where that bound passes the largest
   finite value (Mathri.Hypot.HypotSpec32).
   Both: +inf on an infinite input (even with a NaN), else NaN on a NaN, +0 on two zeros.
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode, Mathri.Dir32Of2; build
   with -frounding-math): also in RD, RU and RZ, bit for bit against the rounding of that mode, the
   largest finite value toward zero past it; the special results as in RN.

   The pairs: random words; close exponents; y near sqrt(m^2 - x^2) for a binary32 midpoint or
   value m (the hard cases of rounding to nearest and of the directed roundings); exact midpoints
   and values from Pythagorean triples; y much smaller than x, aimed at a midpoint or a value;
   near the overflow threshold; subnormals; the special words.

   cc -O2 -DFN=mathri_hypotf_cr -DP=-1 random_hypotf.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#include <fenv.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

float FN(float, float);

static uint32_t b32(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float f32(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

static mpfr_t mx, my, mh, mt, mu;
static long nbad, ntest;

static void bad(float x, float y, float got, const char *why) {
  if (nbad++ < 20)
    printf("BAD %s: x=%a y=%a got=%a\n", why, (double)x, (double)y, (double)got);
}

#ifdef MATHRI_TEST_DIR
static const int dmodes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *dname[3] = {"RD", "RU", "RZ"};
/* FN in the directed mode k */
static float fn_in(int k, float x, float y) {
  fesetround(dmodes[k]);
  float r = FN(x, y);
  fesetround(FE_TONEAREST);
  return r;
}
#endif

static void check(float x, float y) {
  float got = FN(x, y);
  ntest++;
  uint32_t ax = b32(x) & 0x7fffffff, ay = b32(y) & 0x7fffffff;
  /* the special results, in every mode */
  uint32_t sp = 0xffffffff;
  if (ax == 0x7f800000 || ay == 0x7f800000) sp = 0x7f800000;
  else if (ax > 0x7f800000 || ay > 0x7f800000) sp = 0x7fc00000;
  else if (ax == 0 && ay == 0) sp = 0;
  if (sp != 0xffffffff) {
    float g[4] = {got};
#ifdef MATHRI_TEST_DIR
    for (int k = 0; k < 3; k++) g[k + 1] = fn_in(k, x, y);
    int nm = 4;
#else
    int nm = 1;
#endif
    for (int k = 0; k < nm; k++)
      if (sp == 0x7fc00000 ? !isnan(g[k]) : b32(g[k]) != sp)
        bad(x, y, g[k], sp == 0x7f800000 ? "inf" : sp == 0 ? "zero" : "nan");
    return;
  }
  mpfr_set_flt(mx, x, MPFR_RNDN);
  mpfr_set_flt(my, y, MPFR_RNDN);
  mpfr_hypot(mh, mx, my, MPFR_RNDN); /* 400 bits: exact enough for every decision below */
#if P < 0
  float want = mpfr_get_flt(mh, MPFR_RNDN); /* +inf from the threshold up */
  if (b32(got) != b32(want)) bad(x, y, got, "cr");
#ifdef MATHRI_TEST_DIR
  /* RD(h) at 400 bits, h - mt below 2^-399 mt: h may exceed mt by too little for 400 bits (y tiny
     beside x), which the inexact flag tells; RD of binary32 then rounds mt down, RU past it */
  int inex = mpfr_hypot(mt, mx, my, MPFR_RNDD);
  float lo = mpfr_get_flt(mt, MPFR_RNDD), hi = mpfr_get_flt(mt, MPFR_RNDU);
  if (inex != 0 && lo == hi) hi = nextafterf(hi, INFINITY);
  const float dwant[3] = {lo, hi, lo}; /* h > 0: toward zero is down */
  for (int k = 0; k < 3; k++) {
    float g = fn_in(k, x, y);
    if (b32(g) != b32(dwant[k])) bad(x, y, g, dname[k]);
  }
#endif
#else
  /* ulp(h) = 2^max(E - 23, -149), 2^E <= h < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - 23 < -149 ? -149 : E - 23;
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  if (isinf(got)) {
    /* allowed where h + 2^P ulp(h) > 2^128 - 2^104 */
    mpfr_add(mt, mh, mu, MPFR_RNDN);
    mpfr_set_ui_2exp(mx, 0xffffff, 104, MPFR_RNDN);
    if (b32(got) != 0x7f800000 || mpfr_cmp(mt, mx) <= 0) bad(x, y, got, "ovf");
  } else {
    mpfr_set_flt(mt, got, MPFR_RNDN);
    mpfr_sub(mt, mt, mh, MPFR_RNDN);
    mpfr_abs(mt, mt, MPFR_RNDN);
    if (isnan(got) || mpfr_cmp(mt, mu) > 0) bad(x, y, got, "ulp");
  }
#endif
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(400, mx, my, mh, mt, mu, (mpfr_ptr)0);
  for (long i = 0; i < n; i++) check(f32((uint32_t)rnd64()), f32((uint32_t)rnd64()));
  /* close exponents */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)rnd64() & 0x7fffffff;
    uint32_t b = (a & 0x7f800000) + ((uint32_t)rnd64() & 0x01ffffff) - 0x00800000;
    check(f32(a), f32(b & 0x7fffffff));
  }
  /* near midpoints and values: x random, m a midpoint or a value, y about sqrt(m^2 - x^2) */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 280) - 150;
    double X = ldexp((double)(rnd64() % (1u << 24)), e - 24);
    double half = rnd64() & 1 ? 0.5 : 0.0;
    double m = ldexp((double)((rnd64() % (1u << 24)) | (1u << 24)) + half, e - 24 + (int)(rnd64() % 3));
    double Y2 = m * m - X * X;
    if (Y2 <= 0) continue;
    float y0 = (float)sqrt(Y2);
    for (int k = -2; k <= 2; k++) {
      float y = f32(b32(y0) + k);
      check((float)X, y);
      check(y, -(float)X);
    }
  }
  /* exact midpoints and values: Pythagorean triples a^2 + b^2 = c^2, c odd with 25 or 24 bits */
  for (long i = 0; i < 2 * n; i++) {
    uint64_t p = 1024 + rnd64() % 3072, q = 1 + rnd64() % (p - 1);
    if (((p ^ q) & 1) == 0) continue;
    uint64_t a = p * p - q * q, b = 2 * p * q, c = p * p + q * q;
    if (a >= (1u << 24) || b >= (1u << 24) || c >= (1u << 25)) continue;
    int e = (int)(rnd64() % 270) - 150;
    float x = (float)ldexp((double)a, e), y = (float)ldexp((double)b, e);
    check(x, y);
    check(f32(b32(x) + 1), y);
    check(x, f32(b32(y) - 1));
  }
  /* y much smaller than x, aimed at a midpoint or a value m = x + (k + 1/2 or 1) ulp(x) */
  for (long i = 0; i < 4 * n; i++) {
    int e = (int)(rnd64() % 270) - 150;
    uint32_t xi = (uint32_t)(rnd64() % (1u << 23)) | (1u << 23);
    double X = ldexp((double)xi, e);
    int k = (int)(rnd64() % 64);
    long double m = (long double)X + ((long double)k + (rnd64() & 1 ? 0.5L : 1.0L)) * ldexpl(1.0L, e);
    long double Y2 = m * m - (long double)X * X;
    float y0 = (float)sqrtl(Y2);
    for (int j = -3; j <= 3; j++) check((float)X, f32(b32(y0) + j));
  }
  /* the overflow threshold and subnormals */
  for (long i = 0; i < n; i++) {
    uint32_t a = 0x7f000000 + ((uint32_t)rnd64() & 0x007fffff);
    check(f32(a), f32(a - ((uint32_t)rnd64() & 0x00ffffff)));
    check(f32((uint32_t)rnd64() & 0x00ffffff), f32((uint32_t)rnd64() & 0x00ffffff));
  }
  static const uint32_t sp[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000,
                                0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000,
                                0xffc00000, 0x7f800001, 0x7fbfffff};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(f32(sp[i]), f32(sp[j]));
  printf("%ld tests, %ld bad\n", ntest, nbad);
  return nbad != 0;
}
