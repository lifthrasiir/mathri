/* ndtri and ndtrif against MPFR (tests/ext_erfinv.h, tests/ext.h). */
#include "ext_erfinv.h"

/* the inputs that Mathri.TMD.ndtrif_cell lists */
static const uint32_t hard[] = {
  0x005ec673, 0x00d7b0ec, 0x0128be67, 0x03142e27, 0x06adf35d, 0x08d020a4, 0x094e37f9, 0x0a0522d5,
  0x0cd74ce7, 0x1071258e, 0x10c8a59d, 0x11623a3d, 0x117c1133, 0x12339470, 0x124642b7, 0x12d9231e,
  0x132e2083, 0x13c6458c, 0x15801876, 0x15e77484, 0x17ad3470, 0x19cf6cb0, 0x1eff73f5, 0x20119fb0,
  0x207a55bf, 0x24bbbcdf, 0x2796492e, 0x27d66771, 0x284f5cb2, 0x28d4ca5c, 0x2931eb26, 0x2a130154,
  0x2c94c4be, 0x2e2681aa, 0x34378022, 0x346ccbb3, 0x38863b58, 0x3940decb, 0x39dfc24f, 0x39e62cdc,
  0x3ae44f27, 0x3b047366, 0x3b2d9b3a,
};

int main(void) {
  EXT1V(32, mathri_ndtrif_p0, ref_ndtri, 0, 0, 1, 24000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0, 0.25, 6000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0.2499, 0.2501, 6000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0.499, 0.501, 6000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0.7499, 0.7501, 6000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0.99, 1, 6000);
  EXT_BITS(mathri_ndtrif_p0(0.0f), -INFINITY);
  EXT_BITS(mathri_ndtrif_p0(-0.0f), -INFINITY);
  EXT_BITS(mathri_ndtrif_p0(0.5f), 0.0);
  EXT_BITS(mathri_ndtrif_p0(1.0f), INFINITY);
  EXT_BITS(mathri_ndtrif_p0(1.5f), NAN);
  EXT_BITS(mathri_ndtrif_p0(-0.5f), NAN);
  EXT_BITS(mathri_ndtrif_p0(INFINITY), NAN);
  EXT_BITS(mathri_ndtrif_p0(-INFINITY), NAN);
  EXT_BITS(mathri_ndtrif_p0(NAN), NAN);
  EXT1V(32, mathri_ndtrif_cr, ref_ndtri, EXT_CR, 0, 1, 24000);
  EXT1IN(32, mathri_ndtrif_in, ref_ndtri, 0, 1, 16000);
  EXT1(32, mathri_ndtrif_cr, ref_ndtri, EXT_CR, 0, 0.25, 6000);
  EXT1IN(32, mathri_ndtrif_in, ref_ndtri, 0, 0.25, 4000);
  EXT1(32, mathri_ndtrif_cr, ref_ndtri, EXT_CR, 0.2499, 0.2501, 6000);
  EXT1IN(32, mathri_ndtrif_in, ref_ndtri, 0.2499, 0.2501, 4000);
  EXT1(32, mathri_ndtrif_cr, ref_ndtri, EXT_CR, 0.499, 0.501, 6000);
  EXT1IN(32, mathri_ndtrif_in, ref_ndtri, 0.499, 0.501, 4000);
  EXT1(32, mathri_ndtrif_cr, ref_ndtri, EXT_CR, 0.7499, 0.7501, 6000);
  EXT1IN(32, mathri_ndtrif_in, ref_ndtri, 0.7499, 0.7501, 4000);
  EXT1(32, mathri_ndtrif_cr, ref_ndtri, EXT_CR, 0.99, 1, 6000);
  EXT1IN(32, mathri_ndtrif_in, ref_ndtri, 0.99, 1, 4000);
  for (size_t i = 0; i < sizeof hard / sizeof *hard; i++) {
    float h = ext_f32(hard[i]);
    EXT1(32, mathri_ndtrif_cr, ref_ndtri, EXT_CR, h, h, 1);
    EXT1IN(32, mathri_ndtrif_in, ref_ndtri, h, h, 1);
  }
  EXT_BITS(mathri_ndtrif_cr(0.0f), -INFINITY);
  EXT_BITS(mathri_ndtrif_in(0.0f).lo, -INFINITY);
  EXT_BITS(mathri_ndtrif_in(0.0f).hi, -INFINITY);
  EXT_BITS(mathri_ndtrif_cr(-0.0f), -INFINITY);
  EXT_BITS(mathri_ndtrif_in(-0.0f).lo, -INFINITY);
  EXT_BITS(mathri_ndtrif_in(-0.0f).hi, -INFINITY);
  EXT_BITS(mathri_ndtrif_cr(0.5f), 0.0);
  EXT_BITS(mathri_ndtrif_in(0.5f).lo, 0.0);
  EXT_BITS(mathri_ndtrif_in(0.5f).hi, 0.0);
  EXT_BITS(mathri_ndtrif_cr(1.0f), INFINITY);
  EXT_BITS(mathri_ndtrif_in(1.0f).lo, INFINITY);
  EXT_BITS(mathri_ndtrif_in(1.0f).hi, INFINITY);
  EXT_BITS(mathri_ndtrif_cr(1.5f), NAN);
  EXT_BITS(mathri_ndtrif_in(1.5f).lo, NAN);
  EXT_BITS(mathri_ndtrif_in(1.5f).hi, NAN);
  EXT_BITS(mathri_ndtrif_cr(-0.5f), NAN);
  EXT_BITS(mathri_ndtrif_in(-0.5f).lo, NAN);
  EXT_BITS(mathri_ndtrif_in(-0.5f).hi, NAN);
  EXT_BITS(mathri_ndtrif_cr(INFINITY), NAN);
  EXT_BITS(mathri_ndtrif_in(INFINITY).lo, NAN);
  EXT_BITS(mathri_ndtrif_in(INFINITY).hi, NAN);
  EXT_BITS(mathri_ndtrif_cr(-INFINITY), NAN);
  EXT_BITS(mathri_ndtrif_in(-INFINITY).lo, NAN);
  EXT_BITS(mathri_ndtrif_in(-INFINITY).hi, NAN);
  EXT_BITS(mathri_ndtrif_cr(NAN), NAN);
  EXT_BITS(mathri_ndtrif_in(NAN).lo, NAN);
  EXT_BITS(mathri_ndtrif_in(NAN).hi, NAN);
  EXT1V(64, mathri_ndtri_p3, ref_ndtri, 3, 0, 1, 16000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0, 0.25, 4000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0.2499, 0.2501, 4000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0.499, 0.501, 4000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0.7499, 0.7501, 4000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0.99, 1, 4000);
  EXT_BITS(mathri_ndtri_p3(0.0), -INFINITY);
  EXT_BITS(mathri_ndtri_p3(-0.0), -INFINITY);
  EXT_BITS(mathri_ndtri_p3(0.5), 0.0);
  EXT_BITS(mathri_ndtri_p3(1.0), INFINITY);
  EXT_BITS(mathri_ndtri_p3(1.5), NAN);
  EXT_BITS(mathri_ndtri_p3(-0.5), NAN);
  EXT_BITS(mathri_ndtri_p3(INFINITY), NAN);
  EXT_BITS(mathri_ndtri_p3(-INFINITY), NAN);
  EXT_BITS(mathri_ndtri_p3(NAN), NAN);
  return ext_done();
}
