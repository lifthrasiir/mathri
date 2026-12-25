/* siluf and silu against MPFR (tests/ext.h): silu(x) = x/(1 + e^-x), written from the definition; for
 * x < 0, 1 + e^-x does not cancel. The value is never x nor 0 for x != 0: past |x| = 2000, where
 * e^-|x| < 2^-2800 is lost in the precision of y, it is the number below x or a tiny negative one. */
#include "ext.h"

static void ref_silu(mpfr_t y, const mpfr_t x) {
  if (mpfr_number_p(x) && mpfr_cmp_ui(x, 2000) > 0) {
    mpfr_set(y, x, MPFR_RNDN); /* exact */
    mpfr_nextbelow(y);
    return;
  }
  if (mpfr_number_p(x) && mpfr_cmp_si(x, -2000) < 0) {
    mpfr_set_si_2exp(y, -1, -2700, MPFR_RNDN); /* |x|e^-2000 < 2^1024 2^-2885 */
    return;
  }
  mpfr_t e;
  mpfr_init2(e, mpfr_get_prec(y) + 80);
  mpfr_neg(e, x, MPFR_RNDN);
  mpfr_exp(e, e, MPFR_RNDN);
  mpfr_add_ui(e, e, 1, MPFR_RNDN);
  mpfr_div(y, x, e, MPFR_RNDN);
  mpfr_clear(e);
  /* e^-x lost: strictly below x */
  if (mpfr_cmp(y, x) == 0 && mpfr_sgn(x) > 0) mpfr_nextbelow(y);
}

int main(void) {
  /* the core, the sides next to its ends, the tail through the subnormals, and every exponent */
  EXT1V(32, mathri_siluf_cr, ref_silu, EXT_CR, -109.5f, 18.5f, 500000);
  EXT1V(32, mathri_siluf_cr, ref_silu, EXT_CR, -109.5f, -80.f, 150000);
  EXT1V(32, mathri_siluf_cr, ref_silu, EXT_CR, -0x1.fffffep127f, 0x1.fffffep127f, 150000);
  EXT1V(32, mathri_siluf_cr, ref_silu, EXT_CR, -0x1p-24f, 0x1p-24f, 150000);
  EXT1(32, mathri_siluf_p0, ref_silu, 0, -109.5f, 18.5f, 100000);
  EXT1(32, mathri_siluf_p5, ref_silu, 5, -109.5f, 18.5f, 100000);
  EXT1IN(32, mathri_siluf_in, ref_silu, -109.5f, 18.5f, 500000);
  EXT1IN(32, mathri_siluf_in, ref_silu, -109.5f, -80.f, 150000);
  EXT1IN(32, mathri_siluf_in, ref_silu, -0x1.fffffep127f, 0x1.fffffep127f, 150000);
  EXT1IN(32, mathri_siluf_in, ref_silu, -0x1p-24f, 0x1p-24f, 150000);
  volatile float inf = INFINITY, zero = 0.f;
  EXT_BITS(mathri_siluf_cr(inf), INFINITY);
  EXT_BITS(mathri_siluf_cr(-inf), -0.0);
  EXT_BITS(mathri_siluf_cr(zero), 0.0);
  EXT_BITS(mathri_siluf_cr(-zero), -0.0);
  EXT_BITS(mathri_siluf_cr(NAN), NAN);
  EXT_BITS(mathri_siluf_in(inf).lo, INFINITY);
  EXT_BITS(mathri_siluf_in(inf).hi, INFINITY);
  EXT_BITS(mathri_siluf_in(-inf).lo, -0.0);
  EXT_BITS(mathri_siluf_in(-inf).hi, -0.0);
  EXT_BITS(mathri_siluf_in(zero).lo, 0.0);
  EXT_BITS(mathri_siluf_in(-zero).hi, -0.0);
  EXT_BITS(mathri_siluf_in(NAN).lo, NAN);
  EXT_BITS(mathri_siluf_in(NAN).hi, NAN);
  /* binary64: the main path, the left tail by two halves of the exponential, the ends */
  EXT1V(64, mathri_silu_p3, ref_silu, 3, -40.0, 40.0, 100000);
  EXT1V(64, mathri_silu_p3, ref_silu, 3, -689.5, 690.0, 60000);
  EXT1V(64, mathri_silu_p3, ref_silu, 3, -761.0, -688.0, 60000);
  EXT1(64, mathri_silu_p3, ref_silu, 3, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 30000);
  EXT1(64, mathri_silu_p5, ref_silu, 5, -761.0, 700.0, 10000);
  EXT_BITS(mathri_silu_p3((double)inf), INFINITY);
  EXT_BITS(mathri_silu_p3(-(double)inf), -0.0);
  EXT_BITS(mathri_silu_p3((double)zero), 0.0);
  EXT_BITS(mathri_silu_p3(-(double)zero), -0.0);
  EXT_BITS(mathri_silu_p3((double)NAN), NAN);
  return ext_done();
}
