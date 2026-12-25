/* asecf and asec, asec(x) = acos(1/x), against MPFR's own acos of the reciprocal in 512 bits. */
#include "ext.h"

static void ref_asec(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 512);
  mpfr_ui_div(t, 1, x, MPFR_RNDN);
  mpfr_acos(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

int main(void) {
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, 1, 0x1.fffffep127, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, 0x1.000002p0, 1.001, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, 0x1.000002p0, 4, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, -0x1.fffffep127, -0x1.000002p0, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, -1.001, -0x1.000002p0, 16000);
  EXT1V(32, mathri_asecf_p0, ref_asec, 0, 0x1p20, 0x1p60, 16000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, 1, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 1, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, 0x1.0000000000001p0, 1.001, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 0x1.0000000000001p0, 1.001, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, 0x1.0000000000001p0, 4, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 0x1.0000000000001p0, 4, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, -0x1.fffffffffffffp1023, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, -0x1.fffffffffffffp1023, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, -1.001, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, -1.001, -0x1.0000000000001p0, 10000);
  EXT1V(64, mathri_impl_asec_p3, ref_asec, 3, 0x1p20, 0x1p60, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 0x1p20, 0x1p60, 10000);
  EXT_BITS(mathri_asecf_p0(1), (float)(0.0));
  EXT_BITS(mathri_impl_asec_p3(1), 0.0);
  EXT_BITS(mathri_asec_p0(1), 0.0);
  EXT_BITS(mathri_asecf_p0(INFINITY), (float)(M_PI_2));
  EXT_BITS(mathri_impl_asec_p3(INFINITY), M_PI_2);
  EXT_BITS(mathri_asec_p0(INFINITY), M_PI_2);
  EXT_BITS(mathri_asecf_p0(-INFINITY), (float)(M_PI_2));
  EXT_BITS(mathri_impl_asec_p3(-INFINITY), M_PI_2);
  EXT_BITS(mathri_asec_p0(-INFINITY), M_PI_2);
  EXT_BITS(mathri_asecf_p0(0.5), (float)(NAN));
  EXT_BITS(mathri_impl_asec_p3(0.5), NAN);
  EXT_BITS(mathri_asec_p0(0.5), NAN);
  EXT_BITS(mathri_asecf_p0(-0.0), (float)(NAN));
  EXT_BITS(mathri_impl_asec_p3(-0.0), NAN);
  EXT_BITS(mathri_asec_p0(-0.0), NAN);
  EXT_BITS(mathri_asecf_p0(NAN), (float)(NAN));
  EXT_BITS(mathri_impl_asec_p3(NAN), NAN);
  EXT_BITS(mathri_asec_p0(NAN), NAN);
  /* around the thresholds of the branches */
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 1.41, 1.42, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 1.999, 2.001, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, -2.001, -1, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, 0x1p26, 0x1p28, 10000);
  EXT1V(64, mathri_asec_p0, ref_asec, 0, -0x1p55, -0x1p53, 10000);
  return ext_done();
}
