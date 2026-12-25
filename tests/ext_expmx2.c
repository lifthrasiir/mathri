/* expmx2: e^(-x^2), against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

/* x^2 is exact. MPFR's exponent range ends before e^(x^2) for the largest x: from |x| = 1024 on, where
 * every rounding to binary32 and binary64 is the same, the reference is that of 1024. */
static void ref_expmx2(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 320);
  mpfr_set_ui(t, 1024, MPFR_RNDN);
  if (mpfr_cmpabs(x, t) < 0) mpfr_set(t, x, MPFR_RNDN);
  mpfr_sqr(t, t, MPFR_RNDN);
  mpfr_neg(t, t, MPFR_RNDN);
  mpfr_exp(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

#define N 60000

int main(void) {
  EXT1V(32, mathri_expmx2f_cr, ref_expmx2, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, N);
  EXT1IN(32, mathri_expmx2f_in, ref_expmx2, -0x1.fffffep127, 0x1.fffffep127, N);
  EXT1V(32, mathri_expmx2f_cr, ref_expmx2, EXT_CR, -10.5, 10.5, N);
  EXT1IN(32, mathri_expmx2f_in, ref_expmx2, -10.5, 10.5, N);
  EXT1V(32, mathri_expmx2f_cr, ref_expmx2, EXT_CR, 9.2, 10.3, N);
  EXT1IN(32, mathri_expmx2f_in, ref_expmx2, 9.2, 10.3, N);
  EXT1V(32, mathri_expmx2f_cr, ref_expmx2, EXT_CR, -0x1p-12, 0x1p-12, N);
  EXT1IN(32, mathri_expmx2f_in, ref_expmx2, -0x1p-12, 0x1p-12, N);
  EXT1(32, mathri_expmx2f_p0, ref_expmx2, 0, -10.5, 10.5, N);
  EXT1(32, mathri_expmx2f_p7, ref_expmx2, 7, -10.5, 10.5, N);
  EXT_BITS(mathri_expmx2f_cr(0.0f), 1.0f);
  EXT_BITS(mathri_expmx2f_cr(-0.0f), 1.0f);
  EXT_BITS(mathri_expmx2f_cr(INFINITY), 0.0f);
  EXT_BITS(mathri_expmx2f_cr(-INFINITY), 0.0f);
  EXT_BITS(mathri_expmx2f_cr(NAN), NAN);
  EXT_BITS(mathri_expmx2f_p0(0.0f), 1.0f);
  EXT_BITS(mathri_expmx2f_p0(-0.0f), 1.0f);
  EXT_BITS(mathri_expmx2f_p0(INFINITY), 0.0f);
  EXT_BITS(mathri_expmx2f_p0(-INFINITY), 0.0f);
  EXT_BITS(mathri_expmx2f_p0(NAN), NAN);
  EXT_BITS(mathri_expmx2f_in(0.0f).lo, 1.0f);
  EXT_BITS(mathri_expmx2f_in(-0.0f).lo, 1.0f);
  EXT_BITS(mathri_expmx2f_in(INFINITY).lo, 0.0f);
  EXT_BITS(mathri_expmx2f_in(-INFINITY).lo, 0.0f);
  EXT_BITS(mathri_expmx2f_in(NAN).lo, NAN);
  EXT_BITS(mathri_expmx2f_in(0.0f).hi, 1.0f);
  EXT_BITS(mathri_expmx2f_in(-0.0f).hi, 1.0f);
  EXT_BITS(mathri_expmx2f_in(INFINITY).hi, 0.0f);
  EXT_BITS(mathri_expmx2f_in(-INFINITY).hi, 0.0f);
  EXT_BITS(mathri_expmx2f_in(NAN).hi, NAN);
  EXT1V(64, mathri_expmx2_p0, ref_expmx2, 0, -28, 28, N);
  EXT1V(64, mathri_expmx2_p0, ref_expmx2, 0, 26.6, 27.3, N);
  EXT1V(64, mathri_expmx2_p0, ref_expmx2, 0, -0x1p-20, 0x1p-20, N);
  EXT1(64, mathri_expmx2_p0, ref_expmx2, 0, -0x1p1023, 0x1p1023, N);
  EXT1(64, mathri_expmx2_p5, ref_expmx2, 5, -28, 28, N);
  EXT_BITS(mathri_expmx2_p0(0.0), 1.0);
  EXT_BITS(mathri_expmx2_p0(-0.0), 1.0);
  EXT_BITS(mathri_expmx2_p0(INFINITY), 0.0);
  EXT_BITS(mathri_expmx2_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_expmx2_p0(NAN), NAN);
  return ext_done();
}
