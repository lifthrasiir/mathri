/* geluf against MPFR (tests/ext.h): gelu(x) = x*erfc(-x/sqrt(2))/2, written from the definition; the
 * relative condition of erfc is below x^2 + 1. The value is never x nor 0 for x != 0: where
 * 1 - erfc(-x/sqrt(2))/2 is lost in the precision of y it is the number below x, and for x < -40 a
 * tiny negative one. */
#include "ext.h"

static void ref_gelu(mpfr_t y, const mpfr_t x) {
  if (mpfr_cmp_si(x, -40) < 0) {
    mpfr_set_si_2exp(y, -1, -1000, MPFR_RNDN); /* |x|e^-800 < 2^128 2^-1154 */
    return;
  }
  mpfr_t t;
  mpfr_init2(t, mpfr_get_prec(y) + 80);
  mpfr_sqrt_ui(t, 2, MPFR_RNDN);
  mpfr_div(t, x, t, MPFR_RNDN);
  mpfr_neg(t, t, MPFR_RNDN);
  mpfr_erfc(t, t, MPFR_RNDN);
  mpfr_mul(y, x, t, MPFR_RNDN);
  mpfr_div_2ui(y, y, 1, MPFR_RNDN);
  mpfr_clear(t);
  if (mpfr_cmp(y, x) == 0 && mpfr_sgn(x) > 0) mpfr_nextbelow(y);
}

int main(void) {
  /* the core, the sides next to its ends, the tail through the subnormals, and every exponent */
  EXT1V(32, mathri_geluf_cr, ref_gelu, EXT_CR, -14.5f, 6.5f, 100000);
  EXT1V(32, mathri_geluf_cr, ref_gelu, EXT_CR, -14.5f, -12.5f, 30000);
  EXT1V(32, mathri_geluf_cr, ref_gelu, EXT_CR, -0x1.fffffep127f, 0x1.fffffep127f, 30000);
  EXT1V(32, mathri_geluf_cr, ref_gelu, EXT_CR, -0x1p-24f, 0x1p-24f, 30000);
  EXT1(32, mathri_geluf_p0, ref_gelu, 0, -14.5f, 6.5f, 100000);
  EXT1(32, mathri_geluf_p5, ref_gelu, 5, -14.5f, 6.5f, 100000);
  EXT1IN(32, mathri_geluf_in, ref_gelu, -14.5f, 6.5f, 100000);
  EXT1IN(32, mathri_geluf_in, ref_gelu, -14.5f, -12.5f, 30000);
  EXT1IN(32, mathri_geluf_in, ref_gelu, -0x1.fffffep127f, 0x1.fffffep127f, 30000);
  EXT1IN(32, mathri_geluf_in, ref_gelu, -0x1p-24f, 0x1p-24f, 30000);
  volatile float inf = INFINITY, zero = 0.f;
  EXT_BITS(mathri_geluf_cr(inf), INFINITY);
  EXT_BITS(mathri_geluf_cr(-inf), -0.0);
  EXT_BITS(mathri_geluf_cr(zero), 0.0);
  EXT_BITS(mathri_geluf_cr(-zero), -0.0);
  EXT_BITS(mathri_geluf_cr(NAN), NAN);
  EXT_BITS(mathri_geluf_in(inf).lo, INFINITY);
  EXT_BITS(mathri_geluf_in(inf).hi, INFINITY);
  EXT_BITS(mathri_geluf_in(-inf).lo, -0.0);
  EXT_BITS(mathri_geluf_in(-inf).hi, -0.0);
  EXT_BITS(mathri_geluf_in(zero).lo, 0.0);
  EXT_BITS(mathri_geluf_in(-zero).hi, -0.0);
  EXT_BITS(mathri_geluf_in(NAN).lo, NAN);
  EXT_BITS(mathri_geluf_in(NAN).hi, NAN);
  return ext_done();
}
