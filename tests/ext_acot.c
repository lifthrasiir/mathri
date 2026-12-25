/* acotf and acot, acot(x) = atan(1/x), against MPFR's own atan of the reciprocal in 512 bits. */
#include "ext.h"

static void ref_acot(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 512);
  mpfr_ui_div(t, 1, x, MPFR_RNDN);
  mpfr_atan(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

int main(void) {
  EXT1V(32, mathri_acotf_cr, ref_acot, EXT_CR, 0x1p-149, 0x1.fffffep127, 16000);
  EXT1IN(32, mathri_acotf_in, ref_acot, 0x1p-149, 0x1.fffffep127, 16000);
  EXT1V(32, mathri_acotf_cr, ref_acot, EXT_CR, 0.01, 100, 16000);
  EXT1IN(32, mathri_acotf_in, ref_acot, 0.01, 100, 16000);
  EXT1V(32, mathri_acotf_cr, ref_acot, EXT_CR, -0x1.fffffep127, -0x1p-149, 16000);
  EXT1IN(32, mathri_acotf_in, ref_acot, -0x1.fffffep127, -0x1p-149, 16000);
  EXT1V(32, mathri_acotf_cr, ref_acot, EXT_CR, 0x1p-149, 0x1p-100, 16000);
  EXT1IN(32, mathri_acotf_in, ref_acot, 0x1p-149, 0x1p-100, 16000);
  EXT1V(32, mathri_acotf_cr, ref_acot, EXT_CR, 0x1p20, 0x1p60, 16000);
  EXT1IN(32, mathri_acotf_in, ref_acot, 0x1p20, 0x1p60, 16000);
  EXT1V(64, mathri_acot_p0, ref_acot, 0, 0x1p-1074, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_acot_p0, ref_acot, 0, 0.01, 100, 10000);
  EXT1V(64, mathri_acot_p0, ref_acot, 0, -0x1.fffffffffffffp1023, -0x1p-1074, 10000);
  EXT1V(64, mathri_acot_p0, ref_acot, 0, 0x1p-1074, 0x1p-100, 10000);
  EXT1V(64, mathri_acot_p0, ref_acot, 0, 0x1p20, 0x1p60, 10000);
  EXT_BITS(mathri_acot_p0(0.0), M_PI_2);
  EXT_BITS(mathri_acot_p0(-0.0), -M_PI_2);
  EXT_BITS(mathri_acotf_cr(INFINITY), (float)(0.0));
  EXT_BITS(mathri_acot_p0(INFINITY), 0.0);
  EXT_BITS(mathri_acotf_cr(-INFINITY), (float)(-0.0));
  EXT_BITS(mathri_acot_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_acotf_cr(NAN), (float)(NAN));
  EXT_BITS(mathri_acot_p0(NAN), NAN);
  for (int m = 0; m < 4; m++) {
    static const float up[4] = {0x1.921fb6p0f, 0x1.921fb4p0f, 0x1.921fb6p0f, 0x1.921fb4p0f};
    static const float dn[4] = {-0x1.921fb6p0f, -0x1.921fb6p0f, -0x1.921fb4p0f, -0x1.921fb4p0f};
    volatile float z = 0;
    fesetround(ext_modes[m]);
    float a = mathri_acotf_cr(z), b = mathri_acotf_cr(-z);
    fesetround(FE_TONEAREST);
    ext_n += 2;
    if (a != up[m] || b != dn[m]) ext_nbad++, printf("BAD acotf(+-0) %s: %a, %a\n", ext_mname[m], a, b);
  }
  return ext_done();
}
