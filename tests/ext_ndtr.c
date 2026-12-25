/* ndtr: Phi(x) = erfc(-x/sqrt 2)/2, the normal distribution function, against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

static void ref_ndtr(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, 320);
  /* From |x| = 1024 on every rounding to binary32 and binary64 is the same (and MPFR's exponent
   * range ends). Dividing by sqrt 2 costs a relative 2 t^2 2^-320 < 2^-299. */
  mpfr_set_si(t, mpfr_sgn(x) < 0 ? -1024 : 1024, MPFR_RNDN);
  if (mpfr_cmpabs(x, t) < 0) mpfr_set(t, x, MPFR_RNDN);
  mpfr_t r;
  mpfr_init2(r, 320);
  mpfr_sqrt_ui(r, 2, MPFR_RNDN);
  mpfr_div(t, t, r, MPFR_RNDN);
  mpfr_clear(r);
  mpfr_neg(t, t, MPFR_RNDN);
  mpfr_erfc(y, t, MPFR_RNDN);
  mpfr_div_2ui(y, y, 1, MPFR_RNDN);
  if (mpfr_cmp_ui(y, 1) == 0) mpfr_nextbelow(y); /* Phi(x) < 1 */
  mpfr_clear(t);
}

#define N 8000 /* the reference takes about 0.1 ms: MPFR's erfc at 320 bits */
#define N64 1500 /* and here y has 2400 bits */

int main(void) {
  EXT1V(32, mathri_ndtrf_cr, ref_ndtr, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, N);
  EXT1IN(32, mathri_ndtrf_in, ref_ndtr, -0x1.fffffep127, 0x1.fffffep127, N);
  EXT1V(32, mathri_ndtrf_cr, ref_ndtr, EXT_CR, -15, 6, N);
  EXT1IN(32, mathri_ndtrf_in, ref_ndtr, -15, 6, N);
  EXT1V(32, mathri_ndtrf_cr, ref_ndtr, EXT_CR, -0x1.4p-1, 0x1.4p-1, N);
  EXT1IN(32, mathri_ndtrf_in, ref_ndtr, -0x1.4p-1, 0x1.4p-1, N);
  EXT1V(32, mathri_ndtrf_cr, ref_ndtr, EXT_CR, -14.3, -14.0, N);
  EXT1IN(32, mathri_ndtrf_in, ref_ndtr, -14.3, -14.0, N);
  EXT1V(32, mathri_ndtrf_cr, ref_ndtr, EXT_CR, -0x1p-25, 0x1p-25, N);
  EXT1IN(32, mathri_ndtrf_in, ref_ndtr, -0x1p-25, 0x1p-25, N);
  EXT1V(32, mathri_ndtrf_cr, ref_ndtr, EXT_CR, 5.4, 5.6, N);
  EXT1IN(32, mathri_ndtrf_in, ref_ndtr, 5.4, 5.6, N);
  EXT1(32, mathri_ndtrf_p0, ref_ndtr, 0, -15, 6, N);
  EXT1(32, mathri_ndtrf_p7, ref_ndtr, 7, -15, 6, N);
  EXT_BITS(mathri_ndtrf_cr(0.0f), 0.5f);
  EXT_BITS(mathri_ndtrf_cr(-0.0f), 0.5f);
  EXT_BITS(mathri_ndtrf_cr(INFINITY), 1.0f);
  EXT_BITS(mathri_ndtrf_cr(-INFINITY), 0.0f);
  EXT_BITS(mathri_ndtrf_cr(NAN), NAN);
  EXT_BITS(mathri_ndtrf_p0(0.0f), 0.5f);
  EXT_BITS(mathri_ndtrf_p0(-0.0f), 0.5f);
  EXT_BITS(mathri_ndtrf_p0(INFINITY), 1.0f);
  EXT_BITS(mathri_ndtrf_p0(-INFINITY), 0.0f);
  EXT_BITS(mathri_ndtrf_p0(NAN), NAN);
  EXT_BITS(mathri_ndtrf_in(0.0f).lo, 0.5f);
  EXT_BITS(mathri_ndtrf_in(-0.0f).lo, 0.5f);
  EXT_BITS(mathri_ndtrf_in(INFINITY).lo, 1.0f);
  EXT_BITS(mathri_ndtrf_in(-INFINITY).lo, 0.0f);
  EXT_BITS(mathri_ndtrf_in(NAN).lo, NAN);
  EXT_BITS(mathri_ndtrf_in(0.0f).hi, 0.5f);
  EXT_BITS(mathri_ndtrf_in(-0.0f).hi, 0.5f);
  EXT_BITS(mathri_ndtrf_in(INFINITY).hi, 1.0f);
  EXT_BITS(mathri_ndtrf_in(-INFINITY).hi, 0.0f);
  EXT_BITS(mathri_ndtrf_in(NAN).hi, NAN);
  EXT1V(64, mathri_ndtr_p5, ref_ndtr, 5, -39, 9, N64);
  EXT1V(64, mathri_ndtr_p5, ref_ndtr, 5, -38.6, -37, N64);
  EXT1V(64, mathri_ndtr_p5, ref_ndtr, 5, -1, 1, N64);
  EXT1V(64, mathri_ndtr_p5, ref_ndtr, 5, -0x1p-20, 0x1p-20, N64);
  EXT1V(64, mathri_ndtr_p5, ref_ndtr, 5, -0x1p-59, 0x1p-59, N64);
  EXT1(64, mathri_ndtr_p5, ref_ndtr, 5, -0x1p1023, 0x1p1023, N64);
  EXT1(64, mathri_ndtr_p11, ref_ndtr, 11, -39, 9, N64);
  EXT_BITS(mathri_ndtr_p5(0.0), 0.5);
  EXT_BITS(mathri_ndtr_p5(-0.0), 0.5);
  EXT_BITS(mathri_ndtr_p5(INFINITY), 1.0);
  EXT_BITS(mathri_ndtr_p5(-INFINITY), 0.0);
  EXT_BITS(mathri_ndtr_p5(NAN), NAN);
  return ext_done();
}
