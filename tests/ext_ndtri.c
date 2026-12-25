/* ndtri and ndtrif against MPFR (tests/ext_erfinv.h, tests/ext.h). */
#include "ext_erfinv.h"

int main(void) {
  EXT1V(32, mathri_ndtrif_p0, ref_ndtri, 0, 0, 1, 40000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0, 0.25, 10000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0.2499, 0.2501, 10000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0.499, 0.501, 10000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0.7499, 0.7501, 10000);
  EXT1(32, mathri_ndtrif_p0, ref_ndtri, 0, 0.99, 1, 10000);
  EXT_BITS(mathri_ndtrif_p0(0.0f), -INFINITY);
  EXT_BITS(mathri_ndtrif_p0(-0.0f), -INFINITY);
  EXT_BITS(mathri_ndtrif_p0(0.5f), 0.0);
  EXT_BITS(mathri_ndtrif_p0(1.0f), INFINITY);
  EXT_BITS(mathri_ndtrif_p0(1.5f), NAN);
  EXT_BITS(mathri_ndtrif_p0(-0.5f), NAN);
  EXT_BITS(mathri_ndtrif_p0(INFINITY), NAN);
  EXT_BITS(mathri_ndtrif_p0(-INFINITY), NAN);
  EXT_BITS(mathri_ndtrif_p0(NAN), NAN);
  EXT1V(64, mathri_ndtri_p3, ref_ndtri, 3, 0, 1, 20000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0, 0.25, 5000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0.2499, 0.2501, 5000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0.499, 0.501, 5000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0.7499, 0.7501, 5000);
  EXT1(64, mathri_ndtri_p3, ref_ndtri, 3, 0.99, 1, 5000);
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
