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
  EXT2(64, mathri_agm_p6, ref_agm, 6, 0x1p-1074, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 4000);
  EXT2(64, mathri_agm_p6, ref_agm, 6, 1, 2, 1, 2, 2000);
  EXT2(64, mathri_agm_p6, ref_agm, 6, 1, 1.001, 1, 1.001, 2000);
  EXT2(64, mathri_agm_p6, ref_agm, 6, 1, 1, 0x1p-1074, 1, 2000);
  EXT2(64, mathri_agm_p6, ref_agm, 6, 0x1p-1074, 0x1p-1000, 0x1p-1074, 0x1p-1000, 2000);
  EXT2(64, mathri_agm_p6, ref_agm, 6, 0x1p1023, 0x1.fffffffffffffp1023, 0x1p1023, 0x1.fffffffffffffp1023, 2000);
  EXT2(64, mathri_agm_p6, ref_agm, 6, 0x1p1023, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1p-1050, 2000);
  EXT2(64, mathri_agm_p6, ref_agm, 6, 0x1p-502, 0x1p-498, 0x1p-1074, 0x1p-498, 10000);
  EXT_BITS(mathri_agm_p6(0.0, 0.0), 0.0);
  EXT_BITS(mathri_agm_p6(-0.0, 0.0), 0.0);
  EXT_BITS(mathri_agm_p6(-0.0, -0.0), 0.0);
  EXT_BITS(mathri_agm_p6(0.0, 1), 0.0);
  EXT_BITS(mathri_agm_p6(3, -0.0), 0.0);
  EXT_BITS(mathri_agm_p6(0.0, 0x1.fffffffffffffp1023), 0.0);
  EXT_BITS(mathri_agm_p6(INFINITY, 1), INFINITY);
  EXT_BITS(mathri_agm_p6(2, INFINITY), INFINITY);
  EXT_BITS(mathri_agm_p6(INFINITY, INFINITY), INFINITY);
  EXT_BITS(mathri_agm_p6(0x1p-1074, INFINITY), INFINITY);
  EXT_BITS(mathri_agm_p6(INFINITY, 0x1.fffffffffffffp1023), INFINITY);
  EXT_BITS(mathri_agm_p6(INFINITY, 0.0), NAN);
  EXT_BITS(mathri_agm_p6(-0.0, INFINITY), NAN);
  EXT_BITS(mathri_agm_p6(-1, 1), NAN);
  EXT_BITS(mathri_agm_p6(1, -0x1p-1074), NAN);
  EXT_BITS(mathri_agm_p6(-1, -1), NAN);
  EXT_BITS(mathri_agm_p6(0.0, -1), NAN);
  EXT_BITS(mathri_agm_p6(-INFINITY, 1), NAN);
  EXT_BITS(mathri_agm_p6(INFINITY, -INFINITY), NAN);
  EXT_BITS(mathri_agm_p6(0.0, -INFINITY), NAN);
  EXT_BITS(mathri_agm_p6(NAN, 0.0), NAN);
  EXT_BITS(mathri_agm_p6(0.0, NAN), NAN);
  EXT_BITS(mathri_agm_p6(NAN, 1), NAN);
  EXT_BITS(mathri_agm_p6(1, NAN), NAN);
  EXT_BITS(mathri_agm_p6(INFINITY, NAN), NAN);
  EXT_BITS(mathri_agm_p6(NAN, INFINITY), NAN);
  EXT_BITS(mathri_agm_p6(-1, INFINITY), NAN);
  EXT_BITS(mathri_agm_p6(1, 1), 1);
  /* the largest pair: no overflow, within the promise */
  EXT2(64, mathri_agm_p6, ref_agm, 6, 0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 4);
  EXT_BITS(mathri_agm_p6(0x1p-1074, 0x1p-1074), 0x1p-1074);
  return ext_done();
}
