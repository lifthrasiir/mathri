/* The binary64 sind, cosd and tand (docs/sind.md) against MPFR's functions of an angle in 1/360 turns
 * (mpfr_sinu and so on), tests/ext.h. */
#include "ext.h"

#if MATHRI_FMA

static void ref_sind(mpfr_t y, const mpfr_t x) { mpfr_sinu(y, x, 360, MPFR_RNDN); }
static void ref_cosd(mpfr_t y, const mpfr_t x) { mpfr_cosu(y, x, 360, MPFR_RNDN); }
static void ref_tand(mpfr_t y, const mpfr_t x) { mpfr_tanu(y, x, 360, MPFR_RNDN); }

#define N 400000
#define MAXD 0x1.fffffffffffffp1023
#define MIND 0x1p-1074

#define SPECIAL(fn, x, want) do { \
    volatile double x_ = (x); double w_ = (want); \
    EXT_BITS(mathri_##fn##_p0(x_), w_); \
    EXT_BITS(mathri_##fn##_p0_x2((mathri_f64x2){1, x_})[1], w_); \
    EXT_BITS(mathri_##fn##_p0_x8((mathri_f64x8){0, 1, 2, 3, 4, x_})[5], w_); \
  } while (0)

/* The rational values at x = 15k, k mod 24, by the definition: 9 marks an irrational one. */
static double exact_sin(long k) {
  static const double q[13] = {0, 9, 0.5, 9, 9, 9, 1, 9, 9, 9, 0.5, 9, 0};
  long r = ((k % 24) + 24) % 24;
  return r <= 12 ? q[r] : q[r - 12] == 9 ? 9 : -q[r - 12];
}

static void exact_at(double x, long k) { /* x = 15k */
  double s = exact_sin(k), c = exact_sin(k + 6);
  if (s == 0) s = copysign(0, x);
  if (s != 9) SPECIAL(sind, x, s);
  if (c != 9) SPECIAL(cosd, x, c == 0 ? 0 : c);
  long h = k / 12; /* the half-turns of x toward zero */
  double sg = (h & 1 ? -1 : 1);
  if (k % 12 == 0) SPECIAL(tand, x, copysign(0, x) * sg);
  else if (k % 6 == 0) SPECIAL(tand, x, copysign(INFINITY, x) * sg);
  else if (k % 3 == 0) SPECIAL(tand, x, (((k % 12) + 12) % 12 == 3) ? 1 : -1);
}

int main(void) {
#define TEST(fn, ref) do { \
    EXT1V(64, mathri_##fn##_p0, ref, 0, -MAXD, MAXD, N); \
    EXT1V(64, mathri_##fn##_p0, ref, 0, -720, 720, N); \
    EXT1V(64, mathri_##fn##_p0, ref, 0, 0x1p-56, 0x1p-50, N / 8); \
    EXT1V(64, mathri_##fn##_p0, ref, 0, 0x1p28, 0x1p70, N); \
    EXT1(64, mathri_##fn##_p0, ref, 0, MIND, 200 * MIND, 400); \
    SPECIAL(fn, NAN, NAN); SPECIAL(fn, INFINITY, NAN); SPECIAL(fn, -INFINITY, NAN); \
  } while (0)
  TEST(sind, ref_sind);
  TEST(cosd, ref_cosd);
  TEST(tand, ref_tand);
  /* the zeros, the poles and the other rational values */
  SPECIAL(sind, 0.0, 0.0); SPECIAL(sind, -0.0, -0.0);
  SPECIAL(cosd, 0.0, 1.0); SPECIAL(cosd, -0.0, 1.0);
  SPECIAL(tand, 0.0, 0.0); SPECIAL(tand, -0.0, -0.0);
  for (long k = 1; k <= 500; k++) { exact_at(15 * k, k); exact_at(-15 * k, -k); }
  /* large multiples of 15, exact in binary64: 15·m·2^e */
  for (int i = 0; i < 4000; i++) {
    long m = 1 + (long)(ext_next() % 0xffffffffffffull);
    int e = (int)(ext_next() % 960);
    /* m·2^e modulo 24 */
    long r = m % 24;
    for (int j = 0; j < e; j++) r = 2 * r % 24;
    double x = ldexp((double)(15 * m), e);
    if (r == 0) r = 24;
    exact_at(x, r); exact_at(-x, -r);
  }
  return ext_done();
}
#else
int main(void) { return 0; } /* these functions exist with FMA only */
#endif
