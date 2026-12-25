/* acschf and acsch, acsch(x) = asinh(1/x), against MPFR's own asinh of the reciprocal in 512 bits. */
#include "ext.h"

static void ref_acsch(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 512);
  mpfr_ui_div(t, 1, x, MPFR_RNDN);
  mpfr_asinh(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

int main(void) {
  EXT1V(32, mathri_acschf_p0, ref_acsch, 0, 0x1p-149, 0x1.fffffep127, 16000);
  EXT1V(32, mathri_acschf_p0, ref_acsch, 0, 0.01, 100, 16000);
  EXT1V(32, mathri_acschf_p0, ref_acsch, 0, -0x1.fffffep127, -0x1p-149, 16000);
  EXT1V(32, mathri_acschf_p0, ref_acsch, 0, 0x1p-149, 0x1p-100, 16000);
  EXT1V(32, mathri_acschf_p0, ref_acsch, 0, 0x1p20, 0x1p60, 16000);
  EXT1V(64, mathri_impl_acsch_p2, ref_acsch, 2, 0x1p-1074, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, 0x1p-1074, 0x1.fffffffffffffp1023, 10000);
  EXT1V(64, mathri_impl_acsch_p2, ref_acsch, 2, 0.01, 100, 10000);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, 0.01, 100, 10000);
  EXT1V(64, mathri_impl_acsch_p2, ref_acsch, 2, -0x1.fffffffffffffp1023, -0x1p-1074, 10000);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, -0x1.fffffffffffffp1023, -0x1p-1074, 10000);
  EXT1V(64, mathri_impl_acsch_p2, ref_acsch, 2, 0x1p-1074, 0x1p-100, 10000);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, 0x1p-1074, 0x1p-100, 10000);
  EXT1V(64, mathri_impl_acsch_p2, ref_acsch, 2, 0x1p20, 0x1p60, 10000);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, 0x1p20, 0x1p60, 10000);
  EXT_BITS(mathri_acschf_p0(0.0), (float)(INFINITY));
  EXT_BITS(mathri_impl_acsch_p2(0.0), INFINITY);
  EXT_BITS(mathri_acsch_p0(0.0), INFINITY);
  EXT_BITS(mathri_acschf_p0(-0.0), (float)(-INFINITY));
  EXT_BITS(mathri_impl_acsch_p2(-0.0), -INFINITY);
  EXT_BITS(mathri_acsch_p0(-0.0), -INFINITY);
  EXT_BITS(mathri_acschf_p0(INFINITY), (float)(0.0));
  EXT_BITS(mathri_impl_acsch_p2(INFINITY), 0.0);
  EXT_BITS(mathri_acsch_p0(INFINITY), 0.0);
  EXT_BITS(mathri_acschf_p0(-INFINITY), (float)(-0.0));
  EXT_BITS(mathri_impl_acsch_p2(-INFINITY), -0.0);
  EXT_BITS(mathri_acsch_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_acschf_p0(NAN), (float)(NAN));
  EXT_BITS(mathri_impl_acsch_p2(NAN), NAN);
  EXT_BITS(mathri_acsch_p0(NAN), NAN);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, 0x1p-1002, 0x1p-998, 10000);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, 0x1p-402, 0x1p-398, 10000);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, 0x1p-28, 0x1p-22, 10000);
  EXT1V(64, mathri_acsch_p0, ref_acsch, 0, 0x1p24, 0x1p28, 10000);
  return ext_done();
}
