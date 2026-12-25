/* `softmax2f(x, y) = e^x/(e^x + e^y)` against MPFR (tests/ext.h). */
#include "ext.h"

/* 1/(1 + e^(y - x)); y - x is exact at 2300 bits, and beyond +-2^40 the exponential is too large
 * or too small to matter. */
static void ref_softmax2(mpfr_t r, const mpfr_t x, const mpfr_t y) {
  mpfr_t d;
  mpfr_init2(d, 2300);
  mpfr_sub(d, y, x, MPFR_RNDN);
  if (mpfr_cmp_d(d, 0x1p40) > 0) mpfr_set_d(d, 0x1p40, MPFR_RNDN);
  if (mpfr_cmp_d(d, -0x1p40) < 0) mpfr_set_d(d, -0x1p40, MPFR_RNDN);
  mpfr_exp(r, d, MPFR_RNDN);
  mpfr_add_ui(r, r, 1, MPFR_RNDN);
  mpfr_ui_div(r, 1, r, MPFR_RNDN);
  mpfr_clear(d);
}

int main(void) {
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, -0x1.fffffep127, 0x1.fffffep127, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, -100, 100, -100, 100, 150000);
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, -1, 1, -1, 1, 50000);
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, -52, -50, 50, 55, 50000); /* subnormal results */
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, 0x1p20, 0x1.0001p20, 0x1p20, 0x1.0001p20, 20000);
  static const float v[] = {0.0f, -0.0f, 1.0f, -3.5f, 0x1p-149f, 0x1.fffffep127f, -0x1.fffffep127f};
  for (size_t i = 0; i < sizeof v / sizeof *v; i++) {
    EXT_BITS(mathri_softmax2f_p0(INFINITY, v[i]), 1.0);
    EXT_BITS(mathri_softmax2f_p0(v[i], INFINITY), 0.0);
    EXT_BITS(mathri_softmax2f_p0(-INFINITY, v[i]), 0.0);
    EXT_BITS(mathri_softmax2f_p0(v[i], -INFINITY), 1.0);
    EXT_BITS(mathri_softmax2f_p0(NAN, v[i]), NAN);
    EXT_BITS(mathri_softmax2f_p0(v[i], NAN), NAN);
  }
  EXT_BITS(mathri_softmax2f_p0(INFINITY, -INFINITY), 1.0);
  EXT_BITS(mathri_softmax2f_p0(-INFINITY, INFINITY), 0.0);
  EXT_BITS(mathri_softmax2f_p0(INFINITY, INFINITY), NAN);
  EXT_BITS(mathri_softmax2f_p0(-INFINITY, -INFINITY), NAN);
  EXT_BITS(mathri_softmax2f_p0(NAN, INFINITY), NAN);
  EXT_BITS(mathri_softmax2f_p0(-INFINITY, NAN), NAN);
  EXT_BITS(mathri_softmax2f_p0(NAN, NAN), NAN);
  return ext_done();
}
