/* erfif against MPFR (tests/ext.h): erfi(x) = 2/sqrt(pi) * sum x^(2n+1)/(n!(2n+1)), all of whose
 * terms have the sign of x, so nothing cancels. For |x| > 10 the value is above 2^140: 2^200. */
#include "ext.h"

static void ref_erfi(mpfr_t y, const mpfr_t x) {
  if (mpfr_cmp_si(x, 10) > 0 || mpfr_cmp_si(x, -10) < 0) {
    mpfr_set_si_2exp(y, mpfr_sgn(x), 200, MPFR_RNDN);
    return;
  }
  mpfr_prec_t p = mpfr_get_prec(y) + 40;
  mpfr_t z, t, u;
  mpfr_inits2(p, z, t, u, (mpfr_ptr)0);
  mpfr_sqr(z, x, MPFR_RNDN);
  mpfr_set(t, x, MPFR_RNDN); /* x^(2n+1)/n! */
  mpfr_set(y, x, MPFR_RNDN);
  for (unsigned long n = 1; !mpfr_zero_p(x); n++) {
    mpfr_mul(t, t, z, MPFR_RNDN);
    mpfr_div_ui(t, t, n, MPFR_RNDN);
    mpfr_div_ui(u, t, 2 * n + 1, MPFR_RNDN);
    mpfr_add(y, y, u, MPFR_RNDN);
    /* from n = 200 >= 2x^2 on the terms halve at least: the rest is below u */
    if (mpfr_zero_p(u) || (mpfr_get_exp(u) < mpfr_get_exp(y) - (mpfr_exp_t)p &&
                           (n >= 200 || mpfr_cmp_ui(z, 1) < 0))) break;
  }
  mpfr_const_pi(t, MPFR_RNDN);
  mpfr_sqrt(t, t, MPFR_RNDN);
  mpfr_mul_2ui(y, y, 1, MPFR_RNDN);
  mpfr_div(y, y, t, MPFR_RNDN);
  mpfr_clears(z, t, u, (mpfr_ptr)0);
}

int main(void) {
  /* the domain, next to the overflow, every exponent, and the subnormals */
  EXT1V(32, mathri_erfif_cr, ref_erfi, EXT_CR, -9.6f, 9.6f, 40000);
  EXT1V(32, mathri_erfif_cr, ref_erfi, EXT_CR, 9.56f, 9.575f, 10000);
  EXT1V(32, mathri_erfif_cr, ref_erfi, EXT_CR, -0x1.fffffep127f, 0x1.fffffep127f, 20000);
  EXT1V(32, mathri_erfif_cr, ref_erfi, EXT_CR, -0x1p-125f, 0x1p-125f, 10000);
  /* _pN runs _cr's program; the harness wants round-to-nearest's infinity of it, which a directed
   * mode does not give, so its range ends below the overflow */
  EXT1(32, mathri_erfif_p0, ref_erfi, 0, -9.568f, 9.568f, 20000);
  EXT1(32, mathri_erfif_p5, ref_erfi, 5, -9.568f, 9.568f, 20000);
  EXT1IN(32, mathri_erfif_in, ref_erfi, -9.6f, 9.6f, 40000);
  EXT1IN(32, mathri_erfif_in, ref_erfi, 9.56f, 9.575f, 10000);
  EXT1IN(32, mathri_erfif_in, ref_erfi, -0x1.fffffep127f, 0x1.fffffep127f, 20000);
  EXT1IN(32, mathri_erfif_in, ref_erfi, -0x1p-125f, 0x1p-125f, 10000);
  volatile float inf = INFINITY, zero = 0.f;
  EXT_BITS(mathri_erfif_cr(inf), INFINITY);
  EXT_BITS(mathri_erfif_cr(-inf), -INFINITY);
  EXT_BITS(mathri_erfif_cr(zero), 0.0);
  EXT_BITS(mathri_erfif_cr(-zero), -0.0);
  EXT_BITS(mathri_erfif_cr(NAN), NAN);
  EXT_BITS(mathri_erfif_in(inf).lo, INFINITY);
  EXT_BITS(mathri_erfif_in(inf).hi, INFINITY);
  EXT_BITS(mathri_erfif_in(-inf).lo, -INFINITY);
  EXT_BITS(mathri_erfif_in(-inf).hi, -INFINITY);
  EXT_BITS(mathri_erfif_in(zero).lo, 0.0);
  EXT_BITS(mathri_erfif_in(-zero).hi, -0.0);
  EXT_BITS(mathri_erfif_in(NAN).lo, NAN);
  EXT_BITS(mathri_erfif_in(NAN).hi, NAN);
  return ext_done();
}
