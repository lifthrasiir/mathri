/* sind, cosd and tand (docs/sindf.md) against MPFR's functions of an angle in 1/360 turns
 * (mpfr_sinu and so on), tests/ext.h. */
#include "ext.h"

static void ref_sind(mpfr_t y, const mpfr_t x) { mpfr_sinu(y, x, 360, MPFR_RNDN); }
static void ref_cosd(mpfr_t y, const mpfr_t x) { mpfr_cosu(y, x, 360, MPFR_RNDN); }
static void ref_tand(mpfr_t y, const mpfr_t x) { mpfr_tanu(y, x, 360, MPFR_RNDN); }

#define N 400000
#define MAXF 0x1.fffffep127
#define MINF 0x1p-149

#define BOTH(fn, c, x, want) do { \
    volatile float x_ = (x); \
    EXT_BITS(mathri_##fn##_##c(x_), want); \
    EXT_BITS(mathri_##fn##_##c##_x4((mathri_f32x4){1, x_, 2, 3})[1], want); \
    EXT_BITS(mathri_##fn##_##c##_x16((mathri_f32x16){0, 1, 2, 3, x_})[4], want); \
  } while (0)
#define SPECIAL(fn, x, want) do { \
    volatile float y_ = (x); double w_ = (want); \
    BOTH(fn, cr, y_, w_); BOTH(fn, p0, y_, w_); \
    EXT_BITS(mathri_##fn##_in(y_).lo, w_); EXT_BITS(mathri_##fn##_in(y_).hi, w_); \
  } while (0)

/* The rational values at x = 15k, k mod 24, by the definition: 9 marks an irrational one. */
static double exact_sin(long k) {
  static const double q[13] = {0, 9, 0.5, 9, 9, 9, 1, 9, 9, 9, 0.5, 9, 0};
  long r = ((k % 24) + 24) % 24;
  return r <= 12 ? q[r] : q[r - 12] == 9 ? 9 : -q[r - 12];
}

static void exact_at(float x, long k) { /* x = 15k */
  double s = exact_sin(k), c = exact_sin(k + 6);
  if (s == 0) s = copysign(0, x);
  if (s != 9) SPECIAL(sindf, x, s);
  if (c != 9) SPECIAL(cosdf, x, c == 0 ? 0 : c);
  long h = k / 12; /* the half-turns of x toward zero */
  double sg = (h & 1 ? -1 : 1);
  if (k % 12 == 0) SPECIAL(tandf, x, copysign(0, x) * sg);
  else if (k % 6 == 0) SPECIAL(tandf, x, copysign(INFINITY, x) * sg);
  else if (k % 3 == 0) SPECIAL(tandf, x, (((k % 12) + 12) % 12 == 3) ? 1 : -1);
}

int main(void) {
#define TEST(fn, ref) do { \
    EXT1V(32, mathri_##fn##f_cr, ref, EXT_CR, -MAXF, MAXF, N); \
    EXT1V(32, mathri_##fn##f_cr, ref, EXT_CR, -720, 720, N); \
    EXT1(32, mathri_##fn##f_cr, ref, EXT_CR, MINF, 64 * MINF, 200); \
    EXT1V(32, mathri_##fn##f_p0, ref, 0, -MAXF, MAXF, N); \
    EXT1V(32, mathri_##fn##f_p0, ref, 0, -720, 720, N); \
    EXT1IN(32, mathri_##fn##f_in, ref, -MAXF, MAXF, N); \
    EXT1IN(32, mathri_##fn##f_in, ref, -720, 720, N); \
    EXT1IN(32, mathri_##fn##f_in, ref, MINF, 64 * MINF, 200); \
    EXT1IN(32, mathri_##fn##f_in, ref, 0x1p-9, 0x1p-5, 2000); \
    SPECIAL(fn##f, NAN, NAN); SPECIAL(fn##f, INFINITY, NAN); SPECIAL(fn##f, -INFINITY, NAN); \
  } while (0)
  TEST(sind, ref_sind);
  TEST(cosd, ref_cosd);
  TEST(tand, ref_tand);
  /* the zeros, the poles and the other rational values */
  SPECIAL(sindf, 0.f, 0.0); SPECIAL(sindf, -0.f, -0.0);
  SPECIAL(cosdf, 0.f, 1.0); SPECIAL(cosdf, -0.f, 1.0);
  SPECIAL(tandf, 0.f, 0.0); SPECIAL(tandf, -0.f, -0.0);
  for (long k = 1; k <= 500; k++) { exact_at(15 * k, k); exact_at(-15 * k, -k); }
  /* large multiples of 15, exact in binary32: 15·m·2^e */
  for (int i = 0; i < 4000; i++) {
    long m = 1 + (long)(ext_next() % 0xfffff);
    int e = (int)(ext_next() % 104);
    /* m·2^e modulo 24 */
    long r = m % 24;
    for (int j = 0; j < e; j++) r = 2 * r % 24;
    float x = ldexpf((float)(15 * m), e);
    if (r == 0) r = 24;
    exact_at(x, r); exact_at(-x, -r);
  }
  return ext_done();
}
