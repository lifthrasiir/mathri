/* `entrf` and `entr`, `-x log(x)`, against MPFR (tests/ext.h): random x in every mode, with the SPMD versions. */
#include "ext.h"

static void ref_entr(mpfr_t r, const mpfr_t x) {
  mpfr_log(r, x, MPFR_RNDN);
  mpfr_mul(r, r, x, MPFR_RNDN);
  mpfr_neg(r, r, MPFR_RNDN);
}

int main(void) {
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  EXT1V(32, mathri_entrf_p0, ref_entr, 0, 0x1p-149, 0x1.fffffep127, 200000);
  EXT1V(32, mathri_entrf_p0, ref_entr, 0, 0x1.ffp-1, 0x1.01p0, 100000);
  EXT1V(32, mathri_entrf_p0, ref_entr, 0, 0x1p120, 0x1.fffffep127, 100000); /* overflow */
  EXT1V(32, mathri_entrf_p0, ref_entr, 0, 0x1p-149, 0x1p-120, 100000); /* subnormal results */
  EXT1V(64, mathri_entr_p0, ref_entr, 0, 0x1p-1074, 0x1.fffffffffffffp1023, 200000);
  EXT1V(64, mathri_entr_p2, ref_entr, 2, 0x1p-1074, 0x1.fffffffffffffp1023, 200000);
  EXT1V(64, mathri_entr_p0, ref_entr, 0, 0x1.ffffffffff0p-1, 0x1.0000000001p0, 100000);
  EXT1V(64, mathri_entr_p2, ref_entr, 2, 0x1.ffffffffff0p-1, 0x1.0000000001p0, 100000);
  EXT1V(64, mathri_entr_p0, ref_entr, 0, 0x1p1010, 0x1.fffffffffffffp1023, 100000); /* overflow */
  EXT1V(64, mathri_entr_p2, ref_entr, 2, 0x1p1010, 0x1.fffffffffffffp1023, 100000); /* overflow */
  EXT1V(64, mathri_entr_p0, ref_entr, 0, 0x1p-1074, 0x1p-1015, 100000); /* subnormal results */
  EXT1V(64, mathri_entr_p2, ref_entr, 2, 0x1p-1074, 0x1p-1015, 100000); /* subnormal results */
  EXT1V(64, mathri_entr_p0, ref_entr, 0, 0x1.fffffffp-1, 0x1.0000001p0, 100000); /* around |x - 1| = 2^-30 */
  EXT1V(64, mathri_entr_p0, ref_entr, 0, 0x1p399, 0x1p401, 100000); /* the scalings of x */
  EXT1V(64, mathri_entr_p0, ref_entr, 0, 0x1p-401, 0x1p-399, 100000);
  EXT_BITS(mathri_entrf_p0(0.0f), 0.0);
  EXT_BITS(mathri_entrf_p0(-0.0f), 0.0);
  EXT_BITS(mathri_entrf_p0(-0x1p-149f), -INFINITY);
  EXT_BITS(mathri_entrf_p0(-0x1.fffffep127f), -INFINITY);
  EXT_BITS(mathri_entrf_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_entrf_p0(INFINITY), -INFINITY);
  EXT_BITS(mathri_entrf_p0(NAN), NAN);
  EXT_BITS(mathri_entr_p0(0.0), 0.0);
  EXT_BITS(mathri_entr_p2(0.0), 0.0);
  EXT_BITS(mathri_entr_p0(-0.0), 0.0);
  EXT_BITS(mathri_entr_p2(-0.0), 0.0);
  EXT_BITS(mathri_entr_p0(-0x1p-1074), -INFINITY);
  EXT_BITS(mathri_entr_p2(-0x1p-1074), -INFINITY);
  EXT_BITS(mathri_entr_p0(-0x1.fffffffffffffp1023), -INFINITY);
  EXT_BITS(mathri_entr_p2(-0x1.fffffffffffffp1023), -INFINITY);
  EXT_BITS(mathri_entr_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_entr_p2(-INFINITY), -INFINITY);
  EXT_BITS(mathri_entr_p0(INFINITY), -INFINITY);
  EXT_BITS(mathri_entr_p2(INFINITY), -INFINITY);
  EXT_BITS(mathri_entr_p0(NAN), NAN);
  EXT_BITS(mathri_entr_p2(NAN), NAN);
  return ext_done();
}
