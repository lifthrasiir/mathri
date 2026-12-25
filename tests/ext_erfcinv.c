/* erfcinv and erfcinvf against MPFR (tests/ext_erfinv.h, tests/ext.h). */
#include "ext_erfinv.h"

int main(void) {
  EXT1V(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 0, 2, 40000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 0, 0.5, 10000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 0.4999, 0.5001, 10000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 0.999, 1.001, 10000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 1.4999, 1.5001, 10000);
  EXT1(32, mathri_erfcinvf_p0, ref_erfcinv, 0, 1.99, 2, 10000);
  EXT_BITS(mathri_erfcinvf_p0(0.0f), INFINITY);
  EXT_BITS(mathri_erfcinvf_p0(-0.0f), INFINITY);
  EXT_BITS(mathri_erfcinvf_p0(1.0f), 0.0);
  EXT_BITS(mathri_erfcinvf_p0(2.0f), -INFINITY);
  EXT_BITS(mathri_erfcinvf_p0(2.5f), NAN);
  EXT_BITS(mathri_erfcinvf_p0(-0.5f), NAN);
  EXT_BITS(mathri_erfcinvf_p0(INFINITY), NAN);
  EXT_BITS(mathri_erfcinvf_p0(-INFINITY), NAN);
  EXT_BITS(mathri_erfcinvf_p0(NAN), NAN);
  EXT1V(64, mathri_erfcinv_p2, ref_erfcinv, 2, 0, 2, 20000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 0, 0.5, 5000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 0.4999, 0.5001, 5000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 0.999, 1.001, 5000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 1.4999, 1.5001, 5000);
  EXT1(64, mathri_erfcinv_p2, ref_erfcinv, 2, 1.99, 2, 5000);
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
