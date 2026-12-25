/* sinhcf, sinh(x)/x, against MPFR (tests/ext.h). */
#include "ext.h"

/* sinh(x)/x, 1 at 0. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_ui(y, 1, MPFR_RNDN); return; }
  mpfr_sinh(y, x, MPFR_RNDN);
  mpfr_div(y, y, x, MPFR_RNDN);
}

static void f32(void) {
  EXT1V(32, mathri_sinhcf_p0, ref, 0, -100, 100, 400000);
  EXT1V(32, mathri_sinhcf_p0, ref, 0, 0x1.77d5p6, 0x1.77d6p6, 40000);
  EXT1V(32, mathri_sinhcf_p0, ref, 0, -1, 1, 400000);
  EXT1V(32, mathri_sinhcf_p0, ref, 0, -0x1p-13, 0x1p-13, 100000);
  EXT1V(32, mathri_sinhcf_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 40000);
  EXT1(32, mathri_sinhcf_p1, ref, 1, -20, 20, 20000);
  EXT_BITS(mathri_sinhcf_p0(0.0f), 1.0);
  EXT_BITS(mathri_sinhcf_p0(-0.0f), 1.0);
  EXT_BITS(mathri_sinhcf_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_sinhcf_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_sinhcf_p0(NAN), NAN);
  EXT_BITS(mathri_sinhcf_p0(0x1.77d5dcp6f), INFINITY);
  EXT_BITS(mathri_sinhcf_p0(-0x1.fffffep127f), INFINITY);
}

int main(void) {
  f32();
  return ext_done();
}
