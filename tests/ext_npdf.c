/* npdf: e^(-x^2/2)/sqrt(2 pi), the density of the normal distribution, against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

/* x^2 is exact. MPFR's exponent range ends before e^(x^2) for the largest x: from |x| = 1024 on, where
 * every rounding to binary32 and binary64 is the same, the reference is that of 1024. */
static void ref_npdf(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 320);
  mpfr_set_ui(t, 1024, MPFR_RNDN);
  if (mpfr_cmpabs(x, t) < 0) mpfr_set(t, x, MPFR_RNDN);
  mpfr_sqr(t, t, MPFR_RNDN);
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  mpfr_neg(t, t, MPFR_RNDN);
  mpfr_exp(y, t, MPFR_RNDN);
  mpfr_const_pi(t, MPFR_RNDN);
  mpfr_mul_2ui(t, t, 1, MPFR_RNDN);
  mpfr_rec_sqrt(t, t, MPFR_RNDN);
  mpfr_mul(y, y, t, MPFR_RNDN);
  mpfr_clear(t);
}

#define N 60000

int main(void) {
  EXT1V(32, mathri_npdff_cr, ref_npdf, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, N);
  EXT1IN(32, mathri_npdff_in, ref_npdf, -0x1.fffffep127, 0x1.fffffep127, N);
  EXT1V(32, mathri_npdff_cr, ref_npdf, EXT_CR, -15, 15, N);
  EXT1IN(32, mathri_npdff_in, ref_npdf, -15, 15, N);
  EXT1V(32, mathri_npdff_cr, ref_npdf, EXT_CR, 13, 14.6, N);
  EXT1IN(32, mathri_npdff_in, ref_npdf, 13, 14.6, N);
  EXT1V(32, mathri_npdff_cr, ref_npdf, EXT_CR, -0x1p-12, 0x1p-12, N);
  EXT1IN(32, mathri_npdff_in, ref_npdf, -0x1p-12, 0x1p-12, N);
  EXT1(32, mathri_npdff_p0, ref_npdf, 0, -15, 15, N);
  EXT1(32, mathri_npdff_p7, ref_npdf, 7, -15, 15, N);
  EXT_BITS(mathri_npdff_cr(INFINITY), 0.0f);
  EXT_BITS(mathri_npdff_cr(-INFINITY), 0.0f);
  EXT_BITS(mathri_npdff_cr(NAN), NAN);
  EXT_BITS(mathri_npdff_p0(INFINITY), 0.0f);
  EXT_BITS(mathri_npdff_p0(-INFINITY), 0.0f);
  EXT_BITS(mathri_npdff_p0(NAN), NAN);
  EXT_BITS(mathri_npdff_in(INFINITY).lo, 0.0f);
  EXT_BITS(mathri_npdff_in(-INFINITY).lo, 0.0f);
  EXT_BITS(mathri_npdff_in(NAN).lo, NAN);
  EXT_BITS(mathri_npdff_in(INFINITY).hi, 0.0f);
  EXT_BITS(mathri_npdff_in(-INFINITY).hi, 0.0f);
  EXT_BITS(mathri_npdff_in(NAN).hi, NAN);
  EXT1V(64, mathri_npdf_p0, ref_npdf, 0, -39, 39, N);
  EXT1V(64, mathri_npdf_p0, ref_npdf, 0, 37.5, 38.6, N);
  EXT1V(64, mathri_npdf_p0, ref_npdf, 0, -0x1p-20, 0x1p-20, N);
  EXT1(64, mathri_npdf_p0, ref_npdf, 0, -0x1p1023, 0x1p1023, N);
  EXT1(64, mathri_npdf_p5, ref_npdf, 5, -39, 39, N);
  EXT_BITS(mathri_npdf_p0(INFINITY), 0.0);
  EXT_BITS(mathri_npdf_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_npdf_p0(NAN), NAN);
  return ext_done();
}
