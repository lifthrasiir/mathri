/* erfcinv and erfcinvf against MPFR (tests/ext_erfinv.h, tests/ext.h). */
#include "ext_erfinv.h"

/* the inputs that Mathri.TMD.erfcinvf_cell lists */
static const uint32_t hard[] = {
  0x00de097b, 0x01fc29b5, 0x066a781f, 0x07a7a718, 0x0993a93e, 0x0a63782c, 0x0e48e388, 0x0ee622d2,
  0x10193f9b, 0x13a63cf1, 0x15059dca, 0x16772ba2, 0x17a308c8, 0x1d6bb018, 0x1d824159, 0x1ed29b0f,
  0x20dd7d62, 0x22ee30b2, 0x230490cf, 0x261ae2bb, 0x26e987c6, 0x2731e9bf, 0x2742fab0, 0x27f3f21d,
  0x28a3f00e, 0x2998a3de, 0x2b0ef360, 0x2b504980, 0x2bb362d7, 0x2bfa1753, 0x2d818372, 0x303fef3c,
  0x341ef2e1, 0x34247c90, 0x35ac9a4d, 0x37aefae9, 0x380d7398, 0x38f20e66, 0x39909fd3, 0x3aa17b4e,
  0x3bf1575e, 0x3c547b70, 0x3d5633ae, 0x3e51a2b0, 0x3fe5cbaa,
};

int main(void) {
  EXT1V(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 0, 2, 24000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 0, 0.5, 6000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 0.4999, 0.5001, 6000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 0.999, 1.001, 6000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 1.4999, 1.5001, 6000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 1.99, 2, 6000);
  EXT_BITS(mathri_erfcinvf_p0(0.0f), INFINITY);
  EXT_BITS(mathri_erfcinvf_p0(-0.0f), INFINITY);
  EXT_BITS(mathri_erfcinvf_p0(1.0f), 0.0);
  EXT_BITS(mathri_erfcinvf_p0(2.0f), -INFINITY);
  EXT_BITS(mathri_erfcinvf_p0(2.5f), NAN);
  EXT_BITS(mathri_erfcinvf_p0(-0.5f), NAN);
  EXT_BITS(mathri_erfcinvf_p0(INFINITY), NAN);
  EXT_BITS(mathri_erfcinvf_p0(-INFINITY), NAN);
  EXT_BITS(mathri_erfcinvf_p0(NAN), NAN);
  EXT1V(32, mathri_erfcinvf_cr, ref_erfcinv, EXT_CR, 0, 2, 24000);
  EXT1IN(32, mathri_erfcinvf_in, ref_erfcinv, 0, 2, 16000);
  EXT1(32, mathri_erfcinvf_cr, ref_erfcinv, EXT_CR, 0, 0.5, 6000);
  EXT1IN(32, mathri_erfcinvf_in, ref_erfcinv, 0, 0.5, 4000);
  EXT1(32, mathri_erfcinvf_cr, ref_erfcinv, EXT_CR, 0.4999, 0.5001, 6000);
  EXT1IN(32, mathri_erfcinvf_in, ref_erfcinv, 0.4999, 0.5001, 4000);
  EXT1(32, mathri_erfcinvf_cr, ref_erfcinv, EXT_CR, 0.999, 1.001, 6000);
  EXT1IN(32, mathri_erfcinvf_in, ref_erfcinv, 0.999, 1.001, 4000);
  EXT1(32, mathri_erfcinvf_cr, ref_erfcinv, EXT_CR, 1.4999, 1.5001, 6000);
  EXT1IN(32, mathri_erfcinvf_in, ref_erfcinv, 1.4999, 1.5001, 4000);
  EXT1(32, mathri_erfcinvf_cr, ref_erfcinv, EXT_CR, 1.99, 2, 6000);
  EXT1IN(32, mathri_erfcinvf_in, ref_erfcinv, 1.99, 2, 4000);
  for (size_t i = 0; i < sizeof hard / sizeof *hard; i++) {
    float h = ext_f32(hard[i]);
    EXT1(32, mathri_erfcinvf_cr, ref_erfcinv, EXT_CR, h, h, 1);
    EXT1IN(32, mathri_erfcinvf_in, ref_erfcinv, h, h, 1);
  }
  EXT_BITS(mathri_erfcinvf_cr(0.0f), INFINITY);
  EXT_BITS(mathri_erfcinvf_in(0.0f).lo, INFINITY);
  EXT_BITS(mathri_erfcinvf_in(0.0f).hi, INFINITY);
  EXT_BITS(mathri_erfcinvf_cr(-0.0f), INFINITY);
  EXT_BITS(mathri_erfcinvf_in(-0.0f).lo, INFINITY);
  EXT_BITS(mathri_erfcinvf_in(-0.0f).hi, INFINITY);
  EXT_BITS(mathri_erfcinvf_cr(1.0f), 0.0);
  EXT_BITS(mathri_erfcinvf_in(1.0f).lo, 0.0);
  EXT_BITS(mathri_erfcinvf_in(1.0f).hi, 0.0);
  EXT_BITS(mathri_erfcinvf_cr(2.0f), -INFINITY);
  EXT_BITS(mathri_erfcinvf_in(2.0f).lo, -INFINITY);
  EXT_BITS(mathri_erfcinvf_in(2.0f).hi, -INFINITY);
  EXT_BITS(mathri_erfcinvf_cr(2.5f), NAN);
  EXT_BITS(mathri_erfcinvf_in(2.5f).lo, NAN);
  EXT_BITS(mathri_erfcinvf_in(2.5f).hi, NAN);
  EXT_BITS(mathri_erfcinvf_cr(-0.5f), NAN);
  EXT_BITS(mathri_erfcinvf_in(-0.5f).lo, NAN);
  EXT_BITS(mathri_erfcinvf_in(-0.5f).hi, NAN);
  EXT_BITS(mathri_erfcinvf_cr(INFINITY), NAN);
  EXT_BITS(mathri_erfcinvf_in(INFINITY).lo, NAN);
  EXT_BITS(mathri_erfcinvf_in(INFINITY).hi, NAN);
  EXT_BITS(mathri_erfcinvf_cr(-INFINITY), NAN);
  EXT_BITS(mathri_erfcinvf_in(-INFINITY).lo, NAN);
  EXT_BITS(mathri_erfcinvf_in(-INFINITY).hi, NAN);
  EXT_BITS(mathri_erfcinvf_cr(NAN), NAN);
  EXT_BITS(mathri_erfcinvf_in(NAN).lo, NAN);
  EXT_BITS(mathri_erfcinvf_in(NAN).hi, NAN);
  EXT1V(64, mathri_erfcinv_p2, ref_erfcinv, 2, 0, 2, 16000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 0, 0.5, 4000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 0.4999, 0.5001, 4000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 0.999, 1.001, 4000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 1.4999, 1.5001, 4000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 1.99, 2, 4000);
  EXT_BITS(mathri_erfcinv_p2(0.0), INFINITY);
  EXT_BITS(mathri_erfcinv_p2(-0.0), INFINITY);
  EXT_BITS(mathri_erfcinv_p2(1.0), 0.0);
  EXT_BITS(mathri_erfcinv_p2(2.0), -INFINITY);
  EXT_BITS(mathri_erfcinv_p2(2.5), NAN);
  EXT_BITS(mathri_erfcinv_p2(-0.5), NAN);
  EXT_BITS(mathri_erfcinv_p2(INFINITY), NAN);
  EXT_BITS(mathri_erfcinv_p2(-INFINITY), NAN);
  EXT_BITS(mathri_erfcinv_p2(NAN), NAN);
  return ext_done();
}
