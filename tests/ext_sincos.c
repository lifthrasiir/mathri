/* sincosf and sincos against MPFR (tests/ext.h). */
#include "ext.h"

/* Below 2^-60, x and 1 moved toward zero by one place in 320 bits: they round as sin x and cos x in every mode. */
static int tiny(const mpfr_t x) { return mpfr_regular_p(x) && mpfr_get_exp(x) < -60; }
static void ref_sin(mpfr_t y, const mpfr_t x) {
  mpfr_set_prec(y, 320);
  if (tiny(x)) { mpfr_set(y, x, MPFR_RNDN); if (mpfr_signbit(y)) mpfr_nextabove(y); else mpfr_nextbelow(y); }
  else mpfr_sin(y, x, MPFR_RNDN);
}
static void ref_cos(mpfr_t y, const mpfr_t x) {
  mpfr_set_prec(y, 320);
  if (tiny(x)) { mpfr_set_ui(y, 1, MPFR_RNDN); mpfr_nextbelow(y); }
  else mpfr_cos(y, x, MPFR_RNDN);
}

static void f32(void) {
  EXT1SC(32, mathri_sincosf_p0, ref_sin, ref_cos, 0, -10, 10, 200000);
  EXT1SC(32, mathri_sincosf_p0, ref_sin, ref_cos, 0, -0x1p21, 0x1p21, 100000);
  EXT1SC(32, mathri_sincosf_p0, ref_sin, ref_cos, 0, -0x1.fffffep127, 0x1.fffffep127, 40000);
  EXT1SC(32, mathri_sincosf_p1, ref_sin, ref_cos, 1, -10, 10, 10000);
  EXT_BITS(mathri_sincosf_p0(-0.0f).sin, -0.0);
  EXT_BITS(mathri_sincosf_p0(0.0f).sin, 0.0);
  EXT_BITS(mathri_sincosf_p0(-0.0f).cos, 1.0);
  EXT_BITS(mathri_sincosf_p0(INFINITY).sin, NAN);
  EXT_BITS(mathri_sincosf_p0(INFINITY).cos, NAN);
  EXT_BITS(mathri_sincosf_p0(NAN).sin, NAN);
  EXT_BITS(mathri_sincosf_p0(NAN).cos, NAN);
}

static void f64cr(void) {
  EXT1SC(64, mathri_sincos_cr, ref_sin, ref_cos, EXT_CR, -10, 10, 200000);
  EXT1SC(64, mathri_sincos_cr, ref_sin, ref_cos, EXT_CR, -0x1p-20, 0x1p-20, 60000);
  EXT1SC(64, mathri_sincos_cr, ref_sin, ref_cos, EXT_CR, -0x1p-1060, 0x1p-1060, 2000);
  EXT1SC(64, mathri_sincos_cr, ref_sin, ref_cos, EXT_CR, -0x1p31, 0x1p31, 60000);
  EXT1SC(64, mathri_sincos_cr, ref_sin, ref_cos, EXT_CR, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 40000);
  EXT_BITS(mathri_sincos_cr(-0.0).sin, -0.0);
  EXT_BITS(mathri_sincos_cr(0.0).sin, 0.0);
  EXT_BITS(mathri_sincos_cr(-0.0).cos, 1.0);
  EXT_BITS(mathri_sincos_cr(INFINITY).sin, NAN);
  EXT_BITS(mathri_sincos_cr(INFINITY).cos, NAN);
  EXT_BITS(mathri_sincos_cr(NAN).sin, NAN);
  EXT_BITS(mathri_sincos_cr(NAN).cos, NAN);
}

static void f32cr(void) {
  EXT1SC(32, mathri_sincosf_cr, ref_sin, ref_cos, EXT_CR, -10, 10, 200000);
  EXT1SC(32, mathri_sincosf_cr, ref_sin, ref_cos, EXT_CR, -0x1p-20, 0x1p-20, 60000);
  EXT1SC(32, mathri_sincosf_cr, ref_sin, ref_cos, EXT_CR, -0x1p-130, 0x1p-130, 2000);
  EXT1SC(32, mathri_sincosf_cr, ref_sin, ref_cos, EXT_CR, -0x1p21, 0x1p21, 60000);
  EXT1SC(32, mathri_sincosf_cr, ref_sin, ref_cos, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, 40000);
  EXT_BITS(mathri_sincosf_cr(-0.0f).sin, -0.0f);
  EXT_BITS(mathri_sincosf_cr(0.0f).sin, 0.0);
  EXT_BITS(mathri_sincosf_cr(-0.0f).cos, 1.0);
  EXT_BITS(mathri_sincosf_cr(INFINITY).sin, NAN);
  EXT_BITS(mathri_sincosf_cr(INFINITY).cos, NAN);
  EXT_BITS(mathri_sincosf_cr(NAN).sin, NAN);
  EXT_BITS(mathri_sincosf_cr(NAN).cos, NAN);
}

static void f64(void) {
  EXT1SC(64, mathri_sincos_p0, ref_sin, ref_cos, 0, -10, 10, 200000);
  EXT1SC(64, mathri_sincos_p0, ref_sin, ref_cos, 0, -0x1p21, 0x1p21, 60000);
  EXT1SC(64, mathri_sincos_p0, ref_sin, ref_cos, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 20000);
  EXT1SC(64, mathri_sincos_p1, ref_sin, ref_cos, 1, -10, 10, 10000);
  EXT_BITS(mathri_sincos_p0(-0.0).sin, -0.0);
  EXT_BITS(mathri_sincos_p0(0.0).sin, 0.0);
  EXT_BITS(mathri_sincos_p0(-0.0).cos, 1.0);
  EXT_BITS(mathri_sincos_p0(INFINITY).sin, NAN);
  EXT_BITS(mathri_sincos_p0(INFINITY).cos, NAN);
  EXT_BITS(mathri_sincos_p0(NAN).sin, NAN);
  EXT_BITS(mathri_sincos_p0(NAN).cos, NAN);
}

int main(void) {
  f32();
  f64();
  f64cr();
  f32cr();
  return ext_done();
}
