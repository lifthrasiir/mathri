/* sinhcf and sinhc, sinh(x)/x, against MPFR (tests/ext.h). */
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

#ifdef SINHC64 /* sinhc is not registered: docs/sinhc.md */
static void f64(void) {
  EXT1V(64, mathri_sinhc_p3, ref, 3, -720, 720, 300000);
  EXT1V(64, mathri_sinhc_p3, ref, 3, 717, 718, 60000);
  EXT1V(64, mathri_sinhc_p3, ref, 3, -1, 1, 300000);
  EXT1V(64, mathri_sinhc_p3, ref, 3, -0x1p-24, 0x1p-24, 100000);
  EXT1(64, mathri_sinhc_p4, ref, 4, -20, 20, 20000);
  EXT_BITS(mathri_sinhc_p3(0.0), 1.0);
  EXT_BITS(mathri_sinhc_p3(-0.0), 1.0);
  EXT_BITS(mathri_sinhc_p3(INFINITY), INFINITY);
  EXT_BITS(mathri_sinhc_p3(-INFINITY), INFINITY);
  EXT_BITS(mathri_sinhc_p3(NAN), NAN);
  EXT_BITS(mathri_sinhc_p3(0x1.668687662925cp9), INFINITY);
  EXT_BITS(mathri_sinhc_p3(-0x1.fffffffffffffp1023), INFINITY);
  EXT1(64, mathri_sinhc_p3, ref, 3, 0x1.668687662925bp9, 0x1.668687662925bp9, 1);
}
#endif

int main(void) {
  f32();
#ifdef SINHC64
  f64();
#endif
  return ext_done();
}
