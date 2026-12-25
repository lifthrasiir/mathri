/* rgammaf and rgamma, 1/Gamma(x), against MPFR (tests/ext.h). */
#include "ext.h"

/* 1/Gamma(x), 0 at 0 and the negative integers. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (mpfr_integer_p(x) && mpfr_sgn(x) <= 0) { mpfr_set_zero(y, 1); return; }
  /* far from 0 the result is 0 or beyond every format: Gamma(x) itself is out of MPFR's range */
  if (mpfr_cmp_ui(x, 2000) > 0) { mpfr_set_ui_2exp(y, 1, -100000, MPFR_RNDN); return; }
  if (mpfr_cmp_si(x, -2000) < 0) { /* the sign of (-1)^(floor(x)) */
    mpfr_t f;
    mpfr_init2(f, 64);
    mpfr_floor(f, x);
    mpfr_div_2ui(f, f, 1, MPFR_RNDN);
    mpfr_set_si_2exp(y, mpfr_integer_p(f) ? 1 : -1, 100000, MPFR_RNDN);
    mpfr_clear(f);
    return;
  }
  mpfr_t g;
  mpfr_init2(g, 180);
  if (mpfr_get_exp(x) < -3) { /* x/Gamma(1 + x), faster */
    mpfr_add_ui(g, x, 1, MPFR_RNDN);
    mpfr_gamma(g, g, MPFR_RNDN);
    mpfr_div(y, x, g, MPFR_RNDN);
  } else {
    mpfr_gamma(g, x, MPFR_RNDN);
    mpfr_ui_div(y, 1, g, MPFR_RNDN);
  }
  mpfr_clear(g);
}

static void f32(void) {
  EXT1V(32, mathri_rgammaf_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 10000);
  EXT1V(32, mathri_rgammaf_p0, ref, 0, -70, 60, 20000);
  EXT1V(32, mathri_rgammaf_p0, ref, 0, -36, -30, 5000);
  EXT1V(32, mathri_rgammaf_p0, ref, 0, 34, 43, 5000);
  EXT1V(32, mathri_rgammaf_p0, ref, 0, -0x1p-10, 0x1p-10, 5000);
  EXT1(32, mathri_rgammaf_p1, ref, 1, -40, 40, 1000);
  EXT_BITS(mathri_rgammaf_p0(0.0f), 0.0);
  EXT_BITS(mathri_rgammaf_p0(-0.0f), -0.0);
  EXT_BITS(mathri_rgammaf_p0(INFINITY), 0.0);
  EXT_BITS(mathri_rgammaf_p0(-INFINITY), NAN);
  EXT_BITS(mathri_rgammaf_p0(NAN), NAN);
  EXT_BITS(mathri_rgammaf_p0(-100.5f), -INFINITY);
  EXT_BITS(mathri_rgammaf_p0(-101.5f), INFINITY);
  for (int i = 1; i < 1000; i++) {
    EXT_BITS(mathri_rgammaf_p0(-(float)i), 0.0);
    EXT_BITS(mathri_rgammaf_p0(-(float)i * 65537.0f), 0.0);
  }
}

static void f64(void) {
  EXT1V(64, mathri_rgamma_p2, ref, 2, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 5000);
  EXT1V(64, mathri_rgamma_p2, ref, 2, -300, 200, 10000);
  EXT1V(64, mathri_rgamma_p2, ref, 2, -172, -120, 5000);
  EXT1V(64, mathri_rgamma_p2, ref, 2, 170, 180, 5000);
  EXT1V(64, mathri_rgamma_p2, ref, 2, -10, 10, 5000);
  EXT1V(64, mathri_rgamma_p2, ref, 2, -0x1p-1000, 0x1p-1000, 2500);
  EXT1(64, mathri_rgamma_p3, ref, 3, -180, 180, 500);
  /* next to the integers */
  for (int i = 1; i < 260; i++) {
    double k = -(double)i;
    EXT1(64, mathri_rgamma_p2, ref, 2, k * (1 + 0x1p-50), k * (1 - 0x1p-50), 16);
  }
  EXT_BITS(mathri_rgamma_p2(0.0), 0.0);
  EXT_BITS(mathri_rgamma_p2(-0.0), -0.0);
  EXT_BITS(mathri_rgamma_p2(INFINITY), 0.0);
  EXT_BITS(mathri_rgamma_p2(-INFINITY), NAN);
  EXT_BITS(mathri_rgamma_p2(NAN), NAN);
  EXT_BITS(mathri_rgamma_p2(-1000.5), -INFINITY);
  EXT_BITS(mathri_rgamma_p2(-1001.5), INFINITY);
  for (int i = 1; i < 1000; i++) {
    EXT_BITS(mathri_rgamma_p2(-(double)i), 0.0);
    EXT_BITS(mathri_rgamma_p2(-(double)i * 0x1.0001p40), 0.0);
  }
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
