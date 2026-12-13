/* A binary32 atan2 (FN, first argument y) against MPFR on random and hard pairs.

   P < 0 (cr): bit for bit against RN(atan2(y, x)).
   P >= 0 (pN): within 2^P ulp of atan2(y, x) (Mathri.Atan2.Atan2Spec32).
   Both: NaN on a NaN; zeros and infinities bit for bit against RN of C99's values (as MPFR has
   them: atan2(±0, -0) = ±π, atan2(±∞, -∞) = ±3π/4, …).
   With -DMATHRI_TEST_DIR (P < 0, a function correctly rounded in every mode, Mathri.Dir32Of2; build
   with -frounding-math): also in RD, RU and RZ, bit for bit against the rounding of that mode, on
   every pair but the NaNs. With -DMATHRI_TEST_ANY (P >= 0, a function proved in every mode,
   Mathri.AnyMode32Of2; build with -frounding-math): also in RD, RU and RZ, within 2^P ulp, the
   zeros and infinities as in RN.
   With -DMATHRI_TEST_IN (FN an interval version, mathri_f32_in FN(float, float)): lo = RD and
   hi = RU of atan2(y, x), bit for bit (Mathri.Atan2.Atan2Spec32In: a strict enclosure on finite
   nonzero pairs, the ends of the rounding of C99's values elsewhere); [NaN, NaN] on a NaN.

   The pairs: random words; close exponents; every quadrant near the axes and the diagonals; the
   tiny range (x > 0, |y/x| < 2^-26) aimed at a midpoint, and below the clamp (2^-61); the
   continued-fraction convergents of tan m for random midpoints and binary32 values m (the hard
   cases of rounding to nearest and of the directed roundings, which fail Ziv's test or the gate of
   the interval version and run the accurate path) and the closest ones the TMD searches found;
   subnormals; the special words.

   cc -O2 -DFN=mathri_atan2f_cr -DP=-1 random_atan2f.c mathri.o -lmpfr -lgmp; ./a.out [N] */
#include <fenv.h>
#include <math.h>
#include <stdint.h> /* before mpfr.h: mpfr_get_uj */
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef MATHRI_TEST_IN
typedef struct mathri_f32_in { float lo, hi; } mathri_f32_in;
mathri_f32_in FN(float, float);
#else
float FN(float, float);
#endif

typedef unsigned __int128 u128;

static uint32_t b32(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float f32(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t st = 12345;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

static mpfr_t mx, my, mh, mt, mu, mw;
static long nbad, ntest, nhard;

static void bad(float y, float x, float got, const char *why) {
  if (nbad++ < 20)
    printf("BAD %s: y=%a x=%a got=%a\n", why, (double)y, (double)x, (double)got);
}

/* the rounding of atan2(y, x) to binary32 in the mode r, by MPFR (correct to 24 bits in the binary32
   exponent range) */
static float atan2_r(mpfr_rnd_t r) {
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  int tern = mpfr_atan2(mw, my, mx, r);
  mpfr_subnormalize(mw, tern, r);
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  return mpfr_get_flt(mw, r);
}

#ifdef MATHRI_TEST_IN
static void check(float y, float x) {
  mathri_f32_in got = FN(y, x);
  ntest++;
  if (isnan(x) || isnan(y)) {
    if (!isnan(got.lo) || !isnan(got.hi)) bad(y, x, got.lo, "nan lo");
    return;
  }
  mpfr_set_flt(mx, x, MPFR_RNDN);
  mpfr_set_flt(my, y, MPFR_RNDN);
  float lo = atan2_r(MPFR_RNDD), hi = atan2_r(MPFR_RNDU);
  if (b32(got.lo) != b32(lo)) bad(y, x, got.lo, "lo");
  if (b32(got.hi) != b32(hi)) bad(y, x, got.hi, "hi");
}
#else
#if defined MATHRI_TEST_DIR || defined MATHRI_TEST_ANY
static const int dmodes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
#ifdef MATHRI_TEST_DIR
static const mpfr_rnd_t dmpfr[3] = {MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
#endif
static const char *dname[3] = {"RD", "RU", "RZ"};
#endif

#if P >= 0
/* got within 2^P ulp of atan2(y, x), with y, x in my, mx */
static int close_p(float got) {
  mpfr_atan2(mh, my, mx, MPFR_RNDN); /* 64 bits */
  /* ulp(h) = 2^max(E - 23, -149), 2^E <= |h| < 2^(E+1) */
  long E = mpfr_get_exp(mh) - 1;
  long ue = E - 23 < -149 ? -149 : E - 23;
  mpfr_set_ui_2exp(mu, 1, ue + P, MPFR_RNDN); /* 2^P ulp(h) */
  mpfr_set_flt(mt, got, MPFR_RNDN);
  mpfr_sub(mt, mt, mh, MPFR_RNDN);
  mpfr_abs(mt, mt, MPFR_RNDN);
  return !isnan(got) && !isinf(got) && mpfr_cmp(mt, mu) <= 0;
}
#endif

static void check(float y, float x) {
  float got = FN(y, x);
  ntest++;
  if (isnan(x) || isnan(y)) {
    if (!isnan(got)) bad(y, x, got, "nan");
    return;
  }
  mpfr_set_flt(mx, x, MPFR_RNDN);
  mpfr_set_flt(my, y, MPFR_RNDN);
  float want = atan2_r(MPFR_RNDN);
#if P < 0
  if (b32(got) != b32(want)) bad(y, x, got, "cr");
#ifdef MATHRI_TEST_DIR
  for (int k = 0; k < 3; k++) {
    fesetround(dmodes[k]);
    float g = FN(y, x);
    fesetround(FE_TONEAREST);
    if (b32(g) != b32(atan2_r(dmpfr[k]))) bad(y, x, g, dname[k]);
  }
#endif
#else
  int special = x == 0 || y == 0 || isinf(x) || isinf(y);
  if (special ? b32(got) != b32(want) : !close_p(got)) bad(y, x, got, special ? "special" : "ulp");
#ifdef MATHRI_TEST_ANY
  for (int k = 0; k < 3; k++) {
    fesetround(dmodes[k]);
    float g = FN(y, x);
    fesetround(FE_TONEAREST);
    if (special ? b32(g) != b32(want) : !close_p(g)) bad(y, x, g, dname[k]);
  }
#endif
#endif
}
#endif

/* (±y, ±x) */
static void check4(float y, float x) {
  check(y, x);
  check(-y, x);
  check(y, -x);
  check(-y, -x);
}

/* Y·2^e as a float, Y < 2^25 */
static float scaled(uint64_t Y, int e) { return (float)ldexp((double)Y, e); }

/* The convergents p/q of β·2^-d (β = |tan m|) for a random midpoint or binary32 m in [2^-27, π): each pair
   (kp, kq) in [2^23, 2^24)^2, at a random scale, with y = kp·2^(s + d) and x = ±kq·2^s. */
static void hard(mpfr_t m, mpfr_t b, mpfr_t t, mpfr_t pi2) {
  uint32_t w = 0x32000000u + (uint32_t)(rnd64() % (0x40490fdau - 0x32000000u + 1));
  mpfr_set_flt(m, f32(w), MPFR_RNDN);
  if (rnd64() & 1) { /* a midpoint (round to nearest), else the value (directed roundings) */
    mpfr_set_flt(t, f32(w + 1), MPFR_RNDN);
    mpfr_add(m, m, t, MPFR_RNDN);
    mpfr_mul_2si(m, m, -1, MPFR_RNDN);
  }
  int side = mpfr_cmp(m, pi2) < 0 ? 1 : -1;
  mpfr_tan(b, m, MPFR_RNDN);
  mpfr_abs(b, b, MPFR_RNDN);
  int d = (int)mpfr_get_exp(b) - (int)(rnd64() % 2);
  mpfr_mul_2si(t, b, 100 - d, MPFR_RNDN);
  mpfr_rint(t, t, MPFR_RNDN);
  mpfr_t hi;
  mpfr_init2(hi, 256);
  mpfr_div_2si(hi, t, 64, MPFR_RNDZ);
  mpfr_rint(hi, hi, MPFR_RNDZ);
  uint64_t h = (uint64_t)mpfr_get_uj(hi, MPFR_RNDZ); /* unsigned long has 32 bits on Windows */
  mpfr_mul_2si(hi, hi, 64, MPFR_RNDN);
  mpfr_sub(hi, t, hi, MPFR_RNDN);
  uint64_t l = (uint64_t)mpfr_get_uj(hi, MPFR_RNDZ);
  mpfr_clear(hi);
  u128 num = ((u128)h << 64) | l, den = (u128)1 << 100;
  uint64_t p0 = 0, q0 = 1, p1 = 1, q1 = 0;
  while (den != 0) {
    u128 aq = num / den, r = num - aq * den;
    if (aq >> 40) break;
    u128 p2 = aq * p1 + p0, q2 = aq * q1 + q0;
    if (q2 >= (1u << 24) || p2 >= (1u << 25)) break;
    uint64_t p = (uint64_t)p2, q = (uint64_t)q2;
    uint64_t mx_ = p > q ? p : q, mn = p < q ? p : q;
    /* p = 0 (the first convergent when β·2^-d < 1) gives y = 0, no hard case: skipped */
    uint64_t klo = mn ? ((1u << 23) + mn - 1) / mn : UINT64_MAX, khi = ((1u << 24) - 1) / mx_;
    if (klo <= khi) {
      uint64_t k = klo + rnd64() % (khi - klo + 1);
      int s = (int)(rnd64() % 200) - 100 - 24;
      float y = scaled(k * p, s + d), x = scaled(k * q, s);
      if (side < 0) x = -x;
      nhard++;
      check(y, x);
      check(-y, x);
      check(f32(b32(y) + 1), x);
      check(y, f32(b32(x) + 1));
    }
    p0 = p1; q0 = q1; p1 = p; q1 = q;
    num = den; den = r;
  }
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1000000;
  mpfr_inits2(64, mx, my, mh, mt, mu, (mpfr_ptr)0);
  mpfr_init2(mw, 24);
  for (long i = 0; i < n; i++) check(f32((uint32_t)rnd64()), f32((uint32_t)rnd64()));
  /* close exponents, every quadrant */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)rnd64() & 0x7fffffff;
    uint32_t b = (a & 0x7f800000) + ((uint32_t)rnd64() & 0x01ffffff) - 0x00800000;
    check4(f32(a), f32(b & 0x7fffffff));
  }
  /* near the diagonals: |y| within a few ulp of |x| */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)rnd64() % 0x7f000000 + 0x00800000;
    check4(f32(a), f32(a + (uint32_t)(rnd64() % 9) - 4));
  }
  /* the ratios 2^-70 … 2^0: the tiny range, the clamp, both sides of the axes */
  for (long i = 0; i < n; i++) {
    uint32_t a = (uint32_t)(rnd64() % 0x7c000000) + 0x02000000;
    uint32_t sh = (uint32_t)(rnd64() % 71) << 23;
    float big = f32(a), small = f32(a - sh + ((uint32_t)rnd64() & 0x007fffff) - 0x00400000);
    check4(small, big);
    check4(big, small);
  }
  /* the tiny range aimed at a midpoint: x > 0, y about m·x for a midpoint m < 2^-26 */
  for (long i = 0; i < n; i++) {
    int e = (int)(rnd64() % 34) - 61;
    double m = ldexp((double)((rnd64() % (1u << 23)) | (1u << 23)) + 0.5, e - 23);
    float x = f32((uint32_t)(rnd64() % 0x7e800000) + 0x00800000);
    float y0 = (float)(m * (double)x);
    if (y0 == 0 || isinf(y0)) continue;
    for (int k = -2; k <= 2; k++) check(f32(b32(y0) + k), x);
  }
  /* the hard cases */
  {
    mpfr_t m, b, t, pi2;
    mpfr_inits2(256, m, b, t, pi2, (mpfr_ptr)0);
    mpfr_const_pi(pi2, MPFR_RNDN);
    mpfr_mul_2si(pi2, pi2, -1, MPFR_RNDN);
    for (long i = 0; i < n / 4; i++) hard(m, b, t, pi2);
    mpfr_clears(m, b, t, pi2, (mpfr_ptr)0);
  }
  /* the ratios closest to a binary32 (Mathri.TMD.atan2f_in_tmd) and to a midpoint (atan2f_tmd) */
  {
    static const double hp[][3] = {{6291459, 4194307, -21}, {6291453, 8388602, -20},
                                   {3145731, 2097155, -20}, {3145725, 2097149, -20},
                                   {12582915, 8388611, -22}, {12582909, 16777210, -21}};
    for (unsigned i = 0; i < sizeof hp / sizeof *hp; i++)
      for (int s = -100; s <= 100; s += 25) {
        float y = (float)ldexp(hp[i][0], (int)hp[i][2] + s), x = (float)ldexp(hp[i][1], s);
        nhard++;
        check4(y, x);
      }
  }
  /* subnormals */
  for (long i = 0; i < n; i++) {
    check4(f32((uint32_t)rnd64() & 0x007fffff), f32((uint32_t)rnd64() & 0x007fffff));
    check4(f32((uint32_t)rnd64() & 0x007fffff), f32((uint32_t)rnd64() & 0x7fffffff));
  }
  static const uint32_t sp[] = {0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000,
                                0xbf800000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
                                0x7fc00000, 0xffc00000, 0x7f800001, 0x7fbfffff, 0x32800000,
                                0x0c800000, 0x0c000000};
  for (unsigned i = 0; i < sizeof sp / sizeof *sp; i++)
    for (unsigned j = 0; j < sizeof sp / sizeof *sp; j++) check(f32(sp[i]), f32(sp[j]));
  printf("%ld tests (%ld hard ratios), %ld bad\n", ntest, nhard, nbad);
  return nbad != 0;
}
