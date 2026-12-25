/* agmf and agm against mpfr_agm. */
#include "ext.h"

static void ref_agm(mpfr_t v, const mpfr_t x, const mpfr_t y) { mpfr_agm(v, x, y, MPFR_RNDN); }

int main(void) {
  EXT2(32, mathri_agmf_p0, ref_agm, 0, 0x1p-149, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 40000);
  EXT2(32, mathri_agmf_p0, ref_agm, 0, 1, 2, 1, 2, 20000);
  EXT2(32, mathri_agmf_p0, ref_agm, 0, 1, 1.001, 1, 1.001, 20000);
  EXT2(32, mathri_agmf_p0, ref_agm, 0, 1, 1, 0x1p-149, 1, 20000);
  EXT2(32, mathri_agmf_p0, ref_agm, 0, 0x1p-149, 0x1p-120, 0x1p-149, 0x1p-120, 20000);
  EXT2(32, mathri_agmf_p0, ref_agm, 0, 0x1p127, 0x1.fffffep127, 0x1p127, 0x1.fffffep127, 20000);
  EXT2(32, mathri_agmf_p0, ref_agm, 0, 0x1p127, 0x1.fffffep127, 0x1p-149, 0x1p-140, 20000);
  EXT_BITS(mathri_agmf_p0(0.0, 0.0), 0.0);
  EXT_BITS(mathri_agmf_p0(-0.0, 0.0), 0.0);
  EXT_BITS(mathri_agmf_p0(-0.0, -0.0), 0.0);
  EXT_BITS(mathri_agmf_p0(0.0, 1), 0.0);
  EXT_BITS(mathri_agmf_p0(3, -0.0), 0.0);
  EXT_BITS(mathri_agmf_p0(0.0, 0x1.fffffep127f), 0.0);
  EXT_BITS(mathri_agmf_p0(INFINITY, 1), INFINITY);
  EXT_BITS(mathri_agmf_p0(2, INFINITY), INFINITY);
  EXT_BITS(mathri_agmf_p0(INFINITY, INFINITY), INFINITY);
  EXT_BITS(mathri_agmf_p0(0x1p-149f, INFINITY), INFINITY);
  EXT_BITS(mathri_agmf_p0(INFINITY, 0x1.fffffep127f), INFINITY);
  EXT_BITS(mathri_agmf_p0(INFINITY, 0.0), NAN);
  EXT_BITS(mathri_agmf_p0(-0.0, INFINITY), NAN);
  EXT_BITS(mathri_agmf_p0(-1, 1), NAN);
  EXT_BITS(mathri_agmf_p0(1, -0x1p-149f), NAN);
  EXT_BITS(mathri_agmf_p0(-1, -1), NAN);
  EXT_BITS(mathri_agmf_p0(0.0, -1), NAN);
  EXT_BITS(mathri_agmf_p0(-INFINITY, 1), NAN);
  EXT_BITS(mathri_agmf_p0(INFINITY, -INFINITY), NAN);
  EXT_BITS(mathri_agmf_p0(0.0, -INFINITY), NAN);
  EXT_BITS(mathri_agmf_p0(NAN, 0.0), NAN);
  EXT_BITS(mathri_agmf_p0(0.0, NAN), NAN);
  EXT_BITS(mathri_agmf_p0(NAN, 1), NAN);
  EXT_BITS(mathri_agmf_p0(1, NAN), NAN);
  EXT_BITS(mathri_agmf_p0(INFINITY, NAN), NAN);
  EXT_BITS(mathri_agmf_p0(NAN, INFINITY), NAN);
  EXT_BITS(mathri_agmf_p0(-1, INFINITY), NAN);
  EXT_BITS(mathri_agmf_p0(1, 1), 1);
  EXT_BITS(mathri_agmf_p0(0x1.fffffep127f, 0x1.fffffep127f), 0x1.fffffep127f);
  EXT_BITS(mathri_agmf_p0(0x1p-149f, 0x1p-149f), 0x1p-149f);
  return ext_done();
}
