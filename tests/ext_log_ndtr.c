/* log_ndtr(x) = log Φ(x), against Φ(x) = erfc(-x/√2)/2 in MPFR: log1p(-erfc(x/√2)/2) for x ≥ 0,
 * log(erfc(-x/√2)/2) for -1000 < x < 0, and below, where erfc may leave MPFR's range,
 * -x²/2 + log(erfcx(-x/√2)/2) with the asymptotic expansion of erfcx. */
#include "ext.h"

static void ref_log_ndtr(mpfr_t y, const mpfr_t x) {
  mpfr_t a, b, c, t;
  mpfr_inits2(200, a, b, c, t, (mpfr_ptr)0);
  mpfr_set_ui(a, 2, MPFR_RNDN);
  mpfr_sqrt(a, a, MPFR_RNDN);
  mpfr_div(t, x, a, MPFR_RNDN); /* x/√2 */
  if (mpfr_sgn(x) >= 0) {
    if (mpfr_cmp_ui(x, 1000) > 0) mpfr_set_ui_2exp(c, 1, -100000, MPFR_RNDN); /* Φ(-x) < 2^-700000 */
    else mpfr_erfc(c, t, MPFR_RNDN);
    mpfr_div_si(c, c, -2, MPFR_RNDN);
    /* below 2^-400, log1p(c) = c·(1 - c/2 + …) is c to 400 bits, where mpfr_log1p would work on 1 + c */
    if (mpfr_get_exp(c) < -400) mpfr_set(y, c, MPFR_RNDN);
    else mpfr_log1p(y, c, MPFR_RNDN);
  } else if (mpfr_cmp_si(x, -1000) > 0) {
    mpfr_neg(t, t, MPFR_RNDN);
    mpfr_erfc(c, t, MPFR_RNDN);
    mpfr_div_ui(c, c, 2, MPFR_RNDN);
    mpfr_log(y, c, MPFR_RNDN);
  } else {
    /* erfcx(t)/2 = 1/(2t√π)·Σ_k (-1)^k (2k-1)!!/x^(2k), t = -x/√2 */
    mpfr_neg(t, t, MPFR_RNDN);
    mpfr_sqr(a, x, MPFR_RNDN);
    mpfr_set_ui(b, 1, MPFR_RNDN);
    mpfr_set_ui(c, 0, MPFR_RNDN);
    for (int k = 0; k < 40 && mpfr_get_exp(b) > -160; k++) {
      mpfr_add(c, c, b, MPFR_RNDN);
      mpfr_mul_si(b, b, -(2 * k + 1), MPFR_RNDN);
      mpfr_div(b, b, a, MPFR_RNDN);
    }
    mpfr_const_pi(b, MPFR_RNDN);
    mpfr_sqrt(b, b, MPFR_RNDN);
    mpfr_mul(b, b, t, MPFR_RNDN);
    mpfr_mul_ui(b, b, 2, MPFR_RNDN);
    mpfr_div(c, c, b, MPFR_RNDN);
    mpfr_log(c, c, MPFR_RNDN);
    mpfr_div_ui(a, a, 2, MPFR_RNDN);
    mpfr_sub(y, c, a, MPFR_RNDN);
  }
  mpfr_clears(a, b, c, t, (mpfr_ptr)0);
}

#define NN 40000

int main(void) {
  EXT1V(32, mathri_log_ndtrf_p0, ref_log_ndtr, 0, -40.0f, 15.0f, NN);
  EXT1V(32, mathri_log_ndtrf_p0, ref_log_ndtr, 0, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  EXT1V(32, mathri_log_ndtrf_p5, ref_log_ndtr, 5, -40.0f, 15.0f, NN / 8);
  /* the ends of the program's branches, and of the range: -0x1.6a09e6p+64 is the last in it */
  static const float w[] = {14.25f, -30.0f, -0x1.6a09e4p64f, -0x1.6a09e6p64f, -0x1.6a09e8p64f, 0x1p-149f, -0x1p-149f, 0x1p-126f, 1.0f, -1.0f};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++)
    EXT1(32, mathri_log_ndtrf_p0, ref_log_ndtr, 0, nextafterf(w[i], -INFINITY), nextafterf(w[i], INFINITY), 6);
  EXT_BITS(mathri_log_ndtrf_p0(NAN), NAN);
  EXT_BITS(mathri_log_ndtrf_p0(INFINITY), 0.0);
  EXT_BITS(mathri_log_ndtrf_p0(-INFINITY), -INFINITY);
  return ext_done();
}
