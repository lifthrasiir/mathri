/* erfinv and erfinvf against MPFR (tests/ext_erfinv.h, tests/ext.h). */
#include "ext_erfinv.h"

/* the inputs that Mathri.TMD.erfinvf_cell lists */
static const uint32_t hard[] = {
  0x33bd899d, 0x340ce640, 0x357fb100, 0x3729ed34, 0x3a599421, 0x3bba61fd, 0x3e28c827, 0x3f4b9754,
};

int main(void) {
  EXT1V(32, mathri_erfinvf_p0, ref_erfinv, 0, -1, 1, 24000);
  EXT1(32, mathri_erfinvf_p0, ref_erfinv, 0, -0.5, 0.5, 6000);
  EXT1(32, mathri_erfinvf_p0, ref_erfinv, 0, 0.4999, 0.5001, 6000);
  EXT1(32, mathri_erfinvf_p0, ref_erfinv, 0, 0.99, 1, 6000);
  EXT_BITS(mathri_erfinvf_p0(0.0f), 0.0);
  EXT_BITS(mathri_erfinvf_p0(-0.0f), -0.0);
  EXT_BITS(mathri_erfinvf_p0(1.0f), INFINITY);
  EXT_BITS(mathri_erfinvf_p0(-1.0f), -INFINITY);
  EXT_BITS(mathri_erfinvf_p0(1.5f), NAN);
  EXT_BITS(mathri_erfinvf_p0(-2.0f), NAN);
  EXT_BITS(mathri_erfinvf_p0(INFINITY), NAN);
  EXT_BITS(mathri_erfinvf_p0(-INFINITY), NAN);
  EXT_BITS(mathri_erfinvf_p0(NAN), NAN);
  EXT1V(32, mathri_erfinvf_cr, ref_erfinv, EXT_CR, -1, 1, 24000);
  EXT1IN(32, mathri_erfinvf_in, ref_erfinv, -1, 1, 16000);
  EXT1(32, mathri_erfinvf_cr, ref_erfinv, EXT_CR, -0.5, 0.5, 6000);
  EXT1IN(32, mathri_erfinvf_in, ref_erfinv, -0.5, 0.5, 4000);
  EXT1(32, mathri_erfinvf_cr, ref_erfinv, EXT_CR, 0.4999, 0.5001, 6000);
  EXT1IN(32, mathri_erfinvf_in, ref_erfinv, 0.4999, 0.5001, 4000);
  EXT1(32, mathri_erfinvf_cr, ref_erfinv, EXT_CR, 0.99, 1, 6000);
  EXT1IN(32, mathri_erfinvf_in, ref_erfinv, 0.99, 1, 4000);
  for (size_t i = 0; i < sizeof hard / sizeof *hard; i++) for (int s = 0; s < 2; s++) {
    float h = ext_f32(hard[i] | (uint32_t)s << 31);
    EXT1(32, mathri_erfinvf_cr, ref_erfinv, EXT_CR, h, h, 1);
    EXT1IN(32, mathri_erfinvf_in, ref_erfinv, h, h, 1);
  }
  EXT1IN(32, mathri_erfinvf_in, ref_erfinv, -0x1p-140, 0x1p-140, 2000);
  EXT_BITS(mathri_erfinvf_cr(0.0f), 0.0);
  EXT_BITS(mathri_erfinvf_in(0.0f).lo, 0.0);
  EXT_BITS(mathri_erfinvf_in(0.0f).hi, 0.0);
  EXT_BITS(mathri_erfinvf_cr(-0.0f), -0.0);
  EXT_BITS(mathri_erfinvf_in(-0.0f).lo, -0.0);
  EXT_BITS(mathri_erfinvf_in(-0.0f).hi, -0.0);
  EXT_BITS(mathri_erfinvf_cr(1.0f), INFINITY);
  EXT_BITS(mathri_erfinvf_in(1.0f).lo, INFINITY);
  EXT_BITS(mathri_erfinvf_in(1.0f).hi, INFINITY);
  EXT_BITS(mathri_erfinvf_cr(-1.0f), -INFINITY);
  EXT_BITS(mathri_erfinvf_in(-1.0f).lo, -INFINITY);
  EXT_BITS(mathri_erfinvf_in(-1.0f).hi, -INFINITY);
  EXT_BITS(mathri_erfinvf_cr(1.5f), NAN);
  EXT_BITS(mathri_erfinvf_in(1.5f).lo, NAN);
  EXT_BITS(mathri_erfinvf_in(1.5f).hi, NAN);
  EXT_BITS(mathri_erfinvf_cr(-2.0f), NAN);
  EXT_BITS(mathri_erfinvf_in(-2.0f).lo, NAN);
  EXT_BITS(mathri_erfinvf_in(-2.0f).hi, NAN);
  EXT_BITS(mathri_erfinvf_cr(INFINITY), NAN);
  EXT_BITS(mathri_erfinvf_in(INFINITY).lo, NAN);
  EXT_BITS(mathri_erfinvf_in(INFINITY).hi, NAN);
  EXT_BITS(mathri_erfinvf_cr(-INFINITY), NAN);
  EXT_BITS(mathri_erfinvf_in(-INFINITY).lo, NAN);
  EXT_BITS(mathri_erfinvf_in(-INFINITY).hi, NAN);
  EXT_BITS(mathri_erfinvf_cr(NAN), NAN);
  EXT_BITS(mathri_erfinvf_in(NAN).lo, NAN);
  EXT_BITS(mathri_erfinvf_in(NAN).hi, NAN);
  EXT1V(64, mathri_erfinv_p2, ref_erfinv, 2, -1, 1, 16000);
  EXT1(64, mathri_erfinv_p2, ref_erfinv, 2, -0.5, 0.5, 4000);
  EXT1(64, mathri_erfinv_p2, ref_erfinv, 2, 0.4999, 0.5001, 4000);
  EXT1(64, mathri_erfinv_p2, ref_erfinv, 2, 0.99, 1, 4000);
  EXT_BITS(mathri_erfinv_p2(0.0), 0.0);
  EXT_BITS(mathri_erfinv_p2(-0.0), -0.0);
  EXT_BITS(mathri_erfinv_p2(1.0), INFINITY);
  EXT_BITS(mathri_erfinv_p2(-1.0), -INFINITY);
  EXT_BITS(mathri_erfinv_p2(1.5), NAN);
  EXT_BITS(mathri_erfinv_p2(-2.0), NAN);
  EXT_BITS(mathri_erfinv_p2(INFINITY), NAN);
  EXT_BITS(mathri_erfinv_p2(-INFINITY), NAN);
  EXT_BITS(mathri_erfinv_p2(NAN), NAN);
  return ext_done();
}
