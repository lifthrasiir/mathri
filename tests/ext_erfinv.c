/* erfinv and erfinvf against MPFR (tests/ext_erfinv.h, tests/ext.h). */
#include "ext_erfinv.h"

int main(void) {
  EXT1V(32, mathri_erfinvf_p0, ref_erfinv, 0, -1, 1, 40000);
  EXT1(32, mathri_erfinvf_p0, ref_erfinv, 0, -0.5, 0.5, 10000);
  EXT1(32, mathri_erfinvf_p0, ref_erfinv, 0, 0.4999, 0.5001, 10000);
  EXT1(32, mathri_erfinvf_p0, ref_erfinv, 0, 0.99, 1, 10000);
  EXT_BITS(mathri_erfinvf_p0(0.0f), 0.0);
  EXT_BITS(mathri_erfinvf_p0(-0.0f), -0.0);
  EXT_BITS(mathri_erfinvf_p0(1.0f), INFINITY);
  EXT_BITS(mathri_erfinvf_p0(-1.0f), -INFINITY);
  EXT_BITS(mathri_erfinvf_p0(1.5f), NAN);
  EXT_BITS(mathri_erfinvf_p0(-2.0f), NAN);
  EXT_BITS(mathri_erfinvf_p0(INFINITY), NAN);
  EXT_BITS(mathri_erfinvf_p0(-INFINITY), NAN);
  EXT_BITS(mathri_erfinvf_p0(NAN), NAN);
  EXT1V(64, mathri_erfinv_p2, ref_erfinv, 2, -1, 1, 20000);
  EXT1(64, mathri_erfinv_p2, ref_erfinv, 2, -0.5, 0.5, 5000);
  EXT1(64, mathri_erfinv_p2, ref_erfinv, 2, 0.4999, 0.5001, 5000);
  EXT1(64, mathri_erfinv_p2, ref_erfinv, 2, 0.99, 1, 5000);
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
