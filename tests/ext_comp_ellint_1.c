/* comp_ellint_1f and comp_ellint_1, K(k) = (pi/2)/agm(1, sqrt(1 - k^2)), against MPFR's own agm. */
#include "ext.h"

static void ref_k(mpfr_t y, const mpfr_t k) {
  mpfr_t s, t;
  if (mpfr_cmpabs_ui(k, 1) == 0) { mpfr_set_inf(y, 1); return; }
  mpfr_init2(s, 512);
  mpfr_init2(t, 512);
  mpfr_ui_sub(s, 1, k, MPFR_RNDN);
  mpfr_add_ui(t, k, 1, MPFR_RNDN);
  mpfr_mul(s, s, t, MPFR_RNDN);
  mpfr_sqrt(s, s, MPFR_RNDN);
  mpfr_set_ui(t, 1, MPFR_RNDN);
  mpfr_agm(s, s, t, MPFR_RNDN);
  mpfr_const_pi(t, MPFR_RNDN);
  mpfr_div(t, t, s, MPFR_RNDN);
  mpfr_div_2ui(y, t, 1, MPFR_RNDN);
  mpfr_clears(s, t, (mpfr_ptr)0);
}

int main(void) {
  EXT1V(32, mathri_comp_ellint_1f_p0, ref_k, 0, -1 + 0x1p-10, 1 - 0x1p-10, 16000);
  EXT1V(32, mathri_comp_ellint_1f_p0, ref_k, 0, -1 + 0x1p-24, 1 - 0x1p-24, 16000);
  EXT1V(32, mathri_comp_ellint_1f_p0, ref_k, 0, 0.999, 1 - 0x1p-24, 16000);
  EXT1V(32, mathri_comp_ellint_1f_p0, ref_k, 0, -1 + 0x1p-24, -0.999, 16000);
  EXT1V(32, mathri_comp_ellint_1f_p0, ref_k, 0, 0x1p-30, 0x1p-10, 16000);
  EXT1V(32, mathri_comp_ellint_1f_p0, ref_k, 0, 0.5, 0.99, 16000);
  EXT_BITS(mathri_comp_ellint_1f_p0(1), INFINITY);
  EXT_BITS(mathri_comp_ellint_1f_p0(-1), INFINITY);
  EXT_BITS(mathri_comp_ellint_1f_p0(0x1.000002p0f), NAN);
  EXT_BITS(mathri_comp_ellint_1f_p0(-2), NAN);
  EXT_BITS(mathri_comp_ellint_1f_p0(0x1.fffffep127f), NAN);
  EXT_BITS(mathri_comp_ellint_1f_p0(INFINITY), NAN);
  EXT_BITS(mathri_comp_ellint_1f_p0(-INFINITY), NAN);
  EXT_BITS(mathri_comp_ellint_1f_p0(NAN), NAN);
  EXT1V(64, mathri_comp_ellint_1_p5, ref_k, 5, -1 + 0x1p-10, 1 - 0x1p-10, 10000);
  EXT1V(64, mathri_comp_ellint_1_p5, ref_k, 5, -1 + 0x1p-53, 1 - 0x1p-53, 10000);
  EXT1V(64, mathri_comp_ellint_1_p5, ref_k, 5, 0.999, 1 - 0x1p-53, 10000);
  EXT1V(64, mathri_comp_ellint_1_p5, ref_k, 5, -1 + 0x1p-53, -0.999, 10000);
  EXT1V(64, mathri_comp_ellint_1_p5, ref_k, 5, 0x1p-30, 0x1p-10, 10000);
  EXT1V(64, mathri_comp_ellint_1_p5, ref_k, 5, 0.5, 0.99, 10000);
  EXT_BITS(mathri_comp_ellint_1_p5(1), INFINITY);
  EXT_BITS(mathri_comp_ellint_1_p5(-1), INFINITY);
  EXT_BITS(mathri_comp_ellint_1_p5(0x1.0000000000001p0), NAN);
  EXT_BITS(mathri_comp_ellint_1_p5(-2), NAN);
  EXT_BITS(mathri_comp_ellint_1_p5(0x1.fffffffffffffp1023), NAN);
  EXT_BITS(mathri_comp_ellint_1_p5(INFINITY), NAN);
  EXT_BITS(mathri_comp_ellint_1_p5(-INFINITY), NAN);
  EXT_BITS(mathri_comp_ellint_1_p5(NAN), NAN);
  return ext_done();
}
