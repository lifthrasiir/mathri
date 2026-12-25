/* asechf and asech, asech(x) = acosh(1/x), against MPFR's own acosh of the reciprocal in 512 bits. */
#include "ext.h"

static void ref_asech(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 512);
  mpfr_ui_div(t, 1, x, MPFR_RNDN);
  mpfr_acosh(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

int main(void) {
  EXT1V(32, mathri_asechf_p0, ref_asech, 0, 0x1p-149, 0x1.fffffep-1, 16000);
  EXT1V(32, mathri_asechf_p0, ref_asech, 0, 0.99, 0x1.fffffep-1, 16000);
  EXT1V(32, mathri_asechf_p0, ref_asech, 0, 0.1, 0x1.fffffep-1, 16000);
  EXT1V(32, mathri_asechf_p0, ref_asech, 0, 0x1p-149, 0x1p-100, 16000);
  EXT1V(64, mathri_impl_asech_p3, ref_asech, 3, 0x1p-1074, 0x1.fffffffffffffp-1, 10000);
  EXT1V(64, mathri_asech_p0, ref_asech, 0, 0x1p-1074, 0x1.fffffffffffffp-1, 10000);
  EXT1V(64, mathri_impl_asech_p3, ref_asech, 3, 0.99, 0x1.fffffffffffffp-1, 10000);
  EXT1V(64, mathri_asech_p0, ref_asech, 0, 0.99, 0x1.fffffffffffffp-1, 10000);
  EXT1V(64, mathri_impl_asech_p3, ref_asech, 3, 0.1, 0x1.fffffffffffffp-1, 10000);
  EXT1V(64, mathri_asech_p0, ref_asech, 0, 0.1, 0x1.fffffffffffffp-1, 10000);
  EXT1V(64, mathri_impl_asech_p3, ref_asech, 3, 0x1p-1074, 0x1p-100, 10000);
  EXT1V(64, mathri_asech_p0, ref_asech, 0, 0x1p-1074, 0x1p-100, 10000);
  EXT_BITS(mathri_asechf_p0(1), (float)(0.0));
  EXT_BITS(mathri_impl_asech_p3(1), 0.0);
  EXT_BITS(mathri_asech_p0(1), 0.0);
  EXT_BITS(mathri_asechf_p0(0.0), (float)(INFINITY));
  EXT_BITS(mathri_impl_asech_p3(0.0), INFINITY);
  EXT_BITS(mathri_asech_p0(0.0), INFINITY);
  EXT_BITS(mathri_asechf_p0(-0.0), (float)(INFINITY));
  EXT_BITS(mathri_impl_asech_p3(-0.0), INFINITY);
  EXT_BITS(mathri_asech_p0(-0.0), INFINITY);
  EXT_BITS(mathri_asechf_p0(INFINITY), (float)(NAN));
  EXT_BITS(mathri_impl_asech_p3(INFINITY), NAN);
  EXT_BITS(mathri_asech_p0(INFINITY), NAN);
  EXT_BITS(mathri_asechf_p0(-INFINITY), (float)(NAN));
  EXT_BITS(mathri_impl_asech_p3(-INFINITY), NAN);
  EXT_BITS(mathri_asech_p0(-INFINITY), NAN);
  EXT_BITS(mathri_asechf_p0(-0.5), (float)(NAN));
  EXT_BITS(mathri_impl_asech_p3(-0.5), NAN);
  EXT_BITS(mathri_asech_p0(-0.5), NAN);
  EXT_BITS(mathri_asechf_p0(1.5), (float)(NAN));
  EXT_BITS(mathri_impl_asech_p3(1.5), NAN);
  EXT_BITS(mathri_asech_p0(1.5), NAN);
  EXT_BITS(mathri_asechf_p0(NAN), (float)(NAN));
  EXT_BITS(mathri_impl_asech_p3(NAN), NAN);
  EXT_BITS(mathri_asech_p0(NAN), NAN);
  /* around the thresholds of the branches */
  EXT1V(64, mathri_asech_p0, ref_asech, 0, 0x1p-1002, 0x1p-998, 10000);
  EXT1V(64, mathri_asech_p0, ref_asech, 0, 0x1p-402, 0x1p-398, 10000);
  EXT1V(64, mathri_asech_p0, ref_asech, 0, 0.49, 0.51, 10000);
  EXT1V(64, mathri_asech_p0, ref_asech, 0, 0x1.ffffffp-1, 0x1.fffffffffffffp-1, 10000);
  return ext_done();
}
