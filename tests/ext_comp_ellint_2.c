/* comp_ellint_2f and comp_ellint_2 against E(k) = K(k)*(1 - sum 2^(n-1) c_n^2) over the iteration of the
 * agm (c_0 = k, c_(n+1) = (a_n - b_n)/2), in 512 bits. */
#include "ext.h"

static void ref_e(mpfr_t y, const mpfr_t k) {
  if (mpfr_cmpabs_ui(k, 1) == 0) { mpfr_set_ui(y, 1, MPFR_RNDN); return; }
  mpfr_t a, b, c, s, t;
  mpfr_inits2(512, a, b, c, s, t, (mpfr_ptr)0);
  mpfr_ui_sub(b, 1, k, MPFR_RNDN);
  mpfr_add_ui(t, k, 1, MPFR_RNDN);
  mpfr_mul(b, b, t, MPFR_RNDN);
  mpfr_sqrt(b, b, MPFR_RNDN);
  mpfr_set_ui(a, 1, MPFR_RNDN);
  mpfr_sqr(s, k, MPFR_RNDN);
  mpfr_div_2ui(s, s, 1, MPFR_RNDN);
  for (int n = 0; n < 20; n++) {
    mpfr_sub(c, a, b, MPFR_RNDN);
    mpfr_div_2ui(c, c, 1, MPFR_RNDN);
    mpfr_mul(t, a, b, MPFR_RNDN);
    mpfr_add(a, a, b, MPFR_RNDN);
    mpfr_div_2ui(a, a, 1, MPFR_RNDN);
    mpfr_sqrt(b, t, MPFR_RNDN);
    mpfr_sqr(c, c, MPFR_RNDN);
    mpfr_mul_2ui(c, c, (unsigned long)n, MPFR_RNDN);
    mpfr_add(s, s, c, MPFR_RNDN);
    if (mpfr_zero_p(c) || mpfr_get_exp(c) < -400) break;
  }
  mpfr_ui_sub(s, 1, s, MPFR_RNDN);
  mpfr_const_pi(t, MPFR_RNDN);
  mpfr_mul(s, s, t, MPFR_RNDN);
  mpfr_div(s, s, a, MPFR_RNDN);
  mpfr_div_2ui(y, s, 1, MPFR_RNDN);
  mpfr_clears(a, b, c, s, t, (mpfr_ptr)0);
}

int main(void) {
  EXT1V(32, mathri_comp_ellint_2f_p0, ref_e, 0, -1 + 0x1p-10, 1 - 0x1p-10, 16000);
  EXT1V(32, mathri_comp_ellint_2f_p0, ref_e, 0, -1 + 0x1p-24, 1 - 0x1p-24, 16000);
  EXT1V(32, mathri_comp_ellint_2f_p0, ref_e, 0, 0.999, 1 - 0x1p-24, 16000);
  EXT1V(32, mathri_comp_ellint_2f_p0, ref_e, 0, -1 + 0x1p-24, -0.999, 16000);
  EXT1V(32, mathri_comp_ellint_2f_p0, ref_e, 0, 0x1p-30, 0x1p-10, 16000);
  EXT1V(32, mathri_comp_ellint_2f_p0, ref_e, 0, 0.5, 0.99, 16000);
  EXT_BITS(mathri_comp_ellint_2f_p0(1), 1);
  EXT_BITS(mathri_comp_ellint_2f_p0(-1), 1);
  EXT_BITS(mathri_comp_ellint_2f_p0(0x1.000002p0f), NAN);
  EXT_BITS(mathri_comp_ellint_2f_p0(-2), NAN);
  EXT_BITS(mathri_comp_ellint_2f_p0(0x1.fffffep127f), NAN);
  EXT_BITS(mathri_comp_ellint_2f_p0(INFINITY), NAN);
  EXT_BITS(mathri_comp_ellint_2f_p0(-INFINITY), NAN);
  EXT_BITS(mathri_comp_ellint_2f_p0(NAN), NAN);
  EXT1V(64, mathri_comp_ellint_2_p16, ref_e, 16, -1 + 0x1p-10, 1 - 0x1p-10, 10000);
  EXT1V(64, mathri_comp_ellint_2_p16, ref_e, 16, -1 + 0x1p-53, 1 - 0x1p-53, 10000);
  EXT1V(64, mathri_comp_ellint_2_p16, ref_e, 16, 0.999, 1 - 0x1p-53, 10000);
  EXT1V(64, mathri_comp_ellint_2_p16, ref_e, 16, -1 + 0x1p-53, -0.999, 10000);
  EXT1V(64, mathri_comp_ellint_2_p16, ref_e, 16, 0x1p-30, 0x1p-10, 10000);
  EXT1V(64, mathri_comp_ellint_2_p16, ref_e, 16, 0.5, 0.99, 10000);
  EXT_BITS(mathri_comp_ellint_2_p16(1), 1);
  EXT_BITS(mathri_comp_ellint_2_p16(-1), 1);
  EXT_BITS(mathri_comp_ellint_2_p16(0x1.0000000000001p0), NAN);
  EXT_BITS(mathri_comp_ellint_2_p16(-2), NAN);
  EXT_BITS(mathri_comp_ellint_2_p16(0x1.fffffffffffffp1023), NAN);
  EXT_BITS(mathri_comp_ellint_2_p16(INFINITY), NAN);
  EXT_BITS(mathri_comp_ellint_2_p16(-INFINITY), NAN);
  EXT_BITS(mathri_comp_ellint_2_p16(NAN), NAN);
  return ext_done();
}
