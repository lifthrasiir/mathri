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
    /* below 2^-400, log1p(c) = c·(1 - c/2 + …) is c to 400 bits, where mpfr_log1p would work on 1 + c;
     * c, of 200 bits, is all that y holds */
    if (mpfr_get_exp(c) >= -400) mpfr_log1p(c, c, MPFR_RNDN);
    mpfr_set(y, c, MPFR_RNDN);
  } else if (mpfr_cmp_si(x, -1000) > 0) {
    mpfr_neg(t, t, MPFR_RNDN);
    mpfr_erfc(c, t, MPFR_RNDN);
    mpfr_div_ui(c, c, 2, MPFR_RNDN);
    mpfr_log(c, c, MPFR_RNDN);
    mpfr_set(y, c, MPFR_RNDN);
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

  /* binary64, in its range; past -0x1.6a09e667f3bccp+512 the overflow is checked in round-to-nearest
   * alone: ext.h compares _pN in every mode with round-to-nearest */
  EXT1V(64, mathri_log_ndtr_p5, ref_log_ndtr, 5, -40.0, 39.5, NN / 2);
  EXT1V(64, mathri_log_ndtr_p5, ref_log_ndtr, 5, -2.0, 2.0, NN / 2);
  EXT1V(64, mathri_log_ndtr_p5, ref_log_ndtr, 5, -0x1.6a09e667f3bccp+512, 0x1.fffffffffffffp1023, NN / 2);
  EXT1V(64, mathri_log_ndtr_p5, ref_log_ndtr, 5, 37.0, 39.5, NN / 4);
  EXT1V(64, mathri_log_ndtr_p5, ref_log_ndtr, 5, -0x1.6a09e667f3bccp+512, -0x1p500, NN / 4);
  EXT1(64, mathri_log_ndtr_p12, ref_log_ndtr, 12, -40.0, 39.5, NN / 8);
  static const double d[] = {
    0x1p-60, -0x1p-60, 0x1.fffffffffffffp-61, -0x1.fffffffffffffp-61, 0.0, -0.0, 0x1p-1074, -0x1p-1074,
    0.875, 0x1.bffffffffffffp-1, 39.0, 0x1.37fffffffffffp5, 0x1.fffffffffffffp1023, -0.875, -1.0, 1.0,
    -0x1.6a09e667f3bccp+512, -0x1.6a09e667f3bcbp+512, -0x1.6a09e667f3bcap+512, -0x1p512, -0x1p511
  };
  for (unsigned i = 0; i < sizeof d / sizeof *d; i++) EXT1(64, mathri_log_ndtr_p5, ref_log_ndtr, 5, d[i], d[i], 1);
  static const double o[] = { -0x1.6a09e667f3bcdp+512, -0x1p513, -0x1.fffffffffffffp1023 };
  for (unsigned i = 0; i < sizeof o / sizeof *o; i++) {
    ext_n++;
    if (mathri_log_ndtr_p5(o[i]) != -INFINITY) {
      printf("BAD mathri_log_ndtr_p5 RN %a: no overflow\n", o[i]);
      ext_nbad++;
    }
  }
  EXT_BITS(mathri_log_ndtr_p5((double)NAN), NAN);
  EXT_BITS(mathri_log_ndtr_p5((double)INFINITY), 0.0);
  EXT_BITS(mathri_log_ndtr_p5(-(double)INFINITY), -INFINITY);
  return ext_done();
}
