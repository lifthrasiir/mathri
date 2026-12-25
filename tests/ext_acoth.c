/* acothf and acoth, acoth(x) = atanh(1/x), against MPFR's own atanh of the reciprocal in 512 bits. */
#include "ext.h"

static void ref_acoth(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 512);
  mpfr_ui_div(t, 1, x, MPFR_RNDN);
  mpfr_atanh(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

int main(void) {
  EXT1V(32, mathri_acothf_p0, ref_acoth, 0, 0x1.000002p0, 0x1.fffffep127, 16000);
  EXT1V(32, mathri_acothf_p0, ref_acoth, 0, 0x1.000002p0, 1.001, 16000);
  EXT1V(32, mathri_acothf_p0, ref_acoth, 0, 0x1.000002p0, 4, 16000);
  EXT1V(32, mathri_acothf_p0, ref_acoth, 0, -0x1.fffffep127, -0x1.000002p0, 16000);
  EXT1V(32, mathri_acothf_p0, ref_acoth, 0, -1.001, -0x1.000002p0, 16000);
  EXT1V(32, mathri_acothf_p0, ref_acoth, 0, 0x1p20, 0x1p60, 16000);
  EXT1V(64, mathri_impl_acoth_p2, ref_acoth, 2, 0x1.0000000000001p0, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_acoth_p0, ref_acoth, 0, 0x1.0000000000001p0, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_impl_acoth_p2, ref_acoth, 2, 0x1.0000000000001p0, 1.001, 10000);
  EXT1V(64, mathri_acoth_p0, ref_acoth, 0, 0x1.0000000000001p0, 1.001, 10000);
  EXT1V(64, mathri_impl_acoth_p2, ref_acoth, 2, 0x1.0000000000001p0, 4, 10000);
  EXT1V(64, mathri_acoth_p0, ref_acoth, 0, 0x1.0000000000001p0, 4, 10000);
  EXT1V(64, mathri_impl_acoth_p2, ref_acoth, 2, -0x1.fffffffffffffp1023, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_acoth_p0, ref_acoth, 0, -0x1.fffffffffffffp1023, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_impl_acoth_p2, ref_acoth, 2, -1.001, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_acoth_p0, ref_acoth, 0, -1.001, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_impl_acoth_p2, ref_acoth, 2, 0x1p20, 0x1p60, 10000);
  EXT1V(64, mathri_acoth_p0, ref_acoth, 0, 0x1p20, 0x1p60, 10000);
  EXT_BITS(mathri_acothf_p0(1), (float)(INFINITY));
  EXT_BITS(mathri_impl_acoth_p2(1), INFINITY);
  EXT_BITS(mathri_acoth_p0(1), INFINITY);
  EXT_BITS(mathri_acothf_p0(-1), (float)(-INFINITY));
  EXT_BITS(mathri_impl_acoth_p2(-1), -INFINITY);
  EXT_BITS(mathri_acoth_p0(-1), -INFINITY);
  EXT_BITS(mathri_acothf_p0(INFINITY), (float)(0.0));
  EXT_BITS(mathri_impl_acoth_p2(INFINITY), 0.0);
  EXT_BITS(mathri_acoth_p0(INFINITY), 0.0);
  EXT_BITS(mathri_acothf_p0(-INFINITY), (float)(-0.0));
  EXT_BITS(mathri_impl_acoth_p2(-INFINITY), -0.0);
  EXT_BITS(mathri_acoth_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_acothf_p0(0.5), (float)(NAN));
  EXT_BITS(mathri_impl_acoth_p2(0.5), NAN);
  EXT_BITS(mathri_acoth_p0(0.5), NAN);
  EXT_BITS(mathri_acothf_p0(-0.0), (float)(NAN));
  EXT_BITS(mathri_impl_acoth_p2(-0.0), NAN);
  EXT_BITS(mathri_acoth_p0(-0.0), NAN);
  EXT_BITS(mathri_acothf_p0(NAN), (float)(NAN));
  EXT_BITS(mathri_impl_acoth_p2(NAN), NAN);
  EXT_BITS(mathri_acoth_p0(NAN), NAN);
  /* around the threshold of the branches, 3*2^25 */
  EXT1V(64, mathri_acoth_p0, ref_acoth, 0, 0x1p25, 0x1p28, 10000);
  return ext_done();
}
