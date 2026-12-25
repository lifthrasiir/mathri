/* sinhcf and sinhc, sinh(x)/x, against MPFR (tests/ext.h). */
#include "ext.h"

/* sinh(x)/x, 1 at 0. Past 2000, where MPFR's sinh would soon be an infinity, which a directed mode
 * takes for exact, the value at 2000: above 2^2800, beyond both formats too. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_ui(y, 1, MPFR_RNDN); return; }
  if (mpfr_cmpabs_ui(x, 2000) > 0) {
    mpfr_set_ui(y, 2000, MPFR_RNDN);
    mpfr_sinh(y, y, MPFR_RNDN);
    mpfr_div_ui(y, y, 2000, MPFR_RNDN);
    return;
  }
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
  EXT1V(32, mathri_sinhcf_cr, ref, EXT_CR, -100, 100, 400000);
  EXT1V(32, mathri_sinhcf_cr, ref, EXT_CR, 0x1.77d5p6, 0x1.77d6p6, 40000);
  EXT1V(32, mathri_sinhcf_cr, ref, EXT_CR, -1, 1, 400000);
  EXT1V(32, mathri_sinhcf_cr, ref, EXT_CR, -0x1p-11, 0x1p-11, 100000);
  EXT1V(32, mathri_sinhcf_cr, ref, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, 40000);
  EXT1IN(32, mathri_sinhcf_in, ref, -100, 100, 400000);
  EXT1IN(32, mathri_sinhcf_in, ref, 0x1.77d5p6, 0x1.77d6p6, 40000);
  EXT1IN(32, mathri_sinhcf_in, ref, -1, 1, 400000);
  EXT1IN(32, mathri_sinhcf_in, ref, -0x1p-11, 0x1p-11, 100000);
  EXT1IN(32, mathri_sinhcf_in, ref, -0x1.fffffep127, 0x1.fffffep127, 40000);
  EXT_BITS(mathri_sinhcf_cr(0.0f), 1.0);
  EXT_BITS(mathri_sinhcf_cr(-0.0f), 1.0);
  EXT_BITS(mathri_sinhcf_cr(-INFINITY), INFINITY);
  EXT_BITS(mathri_sinhcf_cr(NAN), NAN);
  EXT1(32, mathri_sinhcf_cr, ref, EXT_CR, 0x1.77d5dcp6, 0x1.77d5dcp6, 1); /* the largest finite in RD and RZ */
  EXT1(32, mathri_sinhcf_cr, ref, EXT_CR, 0x1.77d5dap6, 0x1.77d5dap6, 1);
  EXT1V(32, mathri_sinhcf_cr, ref, EXT_CR, 0x1.2ea814p-4, 0x1.2ea814p-4, 64); /* listed by the axiom */
  EXT_BITS(mathri_sinhcf_in(-0.0f).lo, 1.0);
  EXT_BITS(mathri_sinhcf_in(-0.0f).hi, 1.0);
  EXT_BITS(mathri_sinhcf_in(-INFINITY).lo, INFINITY);
  EXT_BITS(mathri_sinhcf_in(NAN).hi, NAN);
  EXT_BITS(mathri_sinhcf_in(0x1.77d5dcp6f).lo, 0x1.fffffep127);
  EXT_BITS(mathri_sinhcf_in(0x1.77d5dcp6f).hi, INFINITY);
  EXT_BITS(mathri_sinhcf_p0(0.0f), 1.0);
  EXT_BITS(mathri_sinhcf_p0(-0.0f), 1.0);
  EXT_BITS(mathri_sinhcf_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_sinhcf_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_sinhcf_p0(NAN), NAN);
  EXT_BITS(mathri_sinhcf_p0(0x1.77d5dcp6f), INFINITY);
  EXT_BITS(mathri_sinhcf_p0(-0x1.fffffep127f), INFINITY);
}

static void f64(void) {
  EXT1V(64, mathri_sinhc_p0, ref, 0, -720, 720, 300000);
  EXT1V(64, mathri_sinhc_p0, ref, 0, 717, 718, 60000);
  EXT1V(64, mathri_sinhc_p0, ref, 0, -1, 1, 300000);
  EXT1V(64, mathri_sinhc_p0, ref, 0, -27, 27, 300000);
  EXT1V(64, mathri_sinhc_p0, ref, 0, 0.12, 0.13, 100000);
  EXT1V(64, mathri_sinhc_p0, ref, 0, -0x1p-24, 0x1p-24, 100000);
  EXT1(64, mathri_sinhc_p1, ref, 1, -20, 20, 20000);
  EXT_BITS(mathri_sinhc_p0(0.0), 1.0);
  EXT_BITS(mathri_sinhc_p0(-0.0), 1.0);
  EXT_BITS(mathri_sinhc_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_sinhc_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_sinhc_p0(NAN), NAN);
  EXT_BITS(mathri_sinhc_p0(0x1.668687662925cp9), INFINITY);
  EXT_BITS(mathri_sinhc_p0(-0x1.fffffffffffffp1023), INFINITY);
  EXT1(64, mathri_sinhc_p0, ref, 0, 0x1.668687662925bp9, 0x1.668687662925bp9, 1);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
