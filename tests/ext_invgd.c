/* invgd: asinh(tan x), the inverse Gudermannian function, against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

static void ref_invgd(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, mpfr_get_prec(y));
  mpfr_tan(t, x, MPFR_RNDN);
  mpfr_asinh(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

#define N 60000

int main(void) {
  EXT1V(32, mathri_invgdf_p0, ref_invgd, 0, -0x1.921fb4p0, 0x1.921fb4p0, N);
  EXT1V(32, mathri_invgdf_p0, ref_invgd, 0, -0.8, 0.8, N);
  EXT1V(32, mathri_invgdf_p0, ref_invgd, 0, -0x1.1p-12, 0x1.1p-12, N);
  EXT1V(32, mathri_invgdf_p0, ref_invgd, 0, 0x1.92p0, 0x1.921fb4p0, N);
  EXT1V(32, mathri_invgdf_p0, ref_invgd, 0, -0x1p-126, 0x1p-126, N);
  EXT1(32, mathri_invgdf_p7, ref_invgd, 7, -0.8, 0.8, N);
  EXT_BITS(mathri_invgdf_p0(0.0f), 0.0f);
  EXT_BITS(mathri_invgdf_p0(-0.0f), -0.0f);
  EXT_BITS(mathri_invgdf_p0(0x1.921fb6p0f), NAN);
  EXT_BITS(mathri_invgdf_p0(-0x1.921fb6p0f), NAN);
  EXT_BITS(mathri_invgdf_p0(2.0f), NAN);
  EXT_BITS(mathri_invgdf_p0(0x1.fffffep127f), NAN);
  EXT_BITS(mathri_invgdf_p0(INFINITY), NAN);
  EXT_BITS(mathri_invgdf_p0(-INFINITY), NAN);
  EXT_BITS(mathri_invgdf_p0(NAN), NAN);
  return ext_done();
}
