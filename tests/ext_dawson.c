/* dawson(x) = e^(-x²)·∫₀ˣ e^(t²) dt, against e^(-x²)·Σ_k x^(2k+1)/(k!(2k+1)) in MPFR (positive terms)
 * for |x| < 14, and from there against the asymptotic expansion Σ_k (2k-1)!!/(2^(k+1)·x^(2k+1)), whose
 * terms fall below 2^-160 before they grow. */
#include "ext.h"

static void ref_dawson(mpfr_t y, const mpfr_t x) {
  mpfr_t a, p, s, t;
  if (mpfr_zero_p(x)) { mpfr_set(y, x, MPFR_RNDN); return; }
  mpfr_inits2(320, a, p, s, t, (mpfr_ptr)0);
  mpfr_sqr(a, x, MPFR_RNDN);
  if (mpfr_cmpabs(x, (mpfr_set_ui(t, 14, MPFR_RNDN), t)) < 0) {
    mpfr_set(p, x, MPFR_RNDN); /* x^(2k+1)/k! */
    mpfr_set_zero(s, 1);
    for (int k = 0;; k++) {
      mpfr_div_ui(t, p, 2 * k + 1, MPFR_RNDN);
      mpfr_add(s, s, t, MPFR_RNDN);
      if (mpfr_cmp_ui(a, k) < 0 && mpfr_get_exp(t) < mpfr_get_exp(s) - 160) break;
      mpfr_mul(p, p, a, MPFR_RNDN);
      mpfr_div_ui(p, p, k + 1, MPFR_RNDN);
    }
    mpfr_neg(a, a, MPFR_RNDN);
    mpfr_exp(a, a, MPFR_RNDN);
    mpfr_mul(y, s, a, MPFR_RNDN);
  } else {
    mpfr_ui_div(p, 1, x, MPFR_RNDN);
    mpfr_div_2ui(p, p, 1, MPFR_RNDN);
    mpfr_set_zero(s, 1);
    long e = mpfr_get_exp(p);
    for (int k = 0; k < 190; k++) {
      mpfr_add(s, s, p, MPFR_RNDN);
      mpfr_mul_ui(p, p, 2 * k + 1, MPFR_RNDN);
      mpfr_div(p, p, a, MPFR_RNDN);
      mpfr_div_2ui(p, p, 1, MPFR_RNDN);
      if (mpfr_get_exp(p) < e - 300) break; /* one more term than the result needs, for its side */
    }
    mpfr_set(y, s, MPFR_RNDN);
  }
  mpfr_clears(a, p, s, t, (mpfr_ptr)0);
}

#define NN 60000

int main(void) {
  EXT1V(32, mathri_dawsonf_cr, ref_dawson, EXT_CR, -12.0f, 12.0f, NN);
  EXT1V(32, mathri_dawsonf_cr, ref_dawson, EXT_CR, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  EXT1IN(32, mathri_dawsonf_in, ref_dawson, -12.0f, 12.0f, NN);
  EXT1IN(32, mathri_dawsonf_in, ref_dawson, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  /* every input the axiom lists, and every power of two, both signs */
  static const uint32_t near[] = {
    0x39d352c7, 0x3a7a8d33, 0x3a88b9a0, 0x3ac37de2, 0x3ad7a328, 0x3b024ac8, 0x3b50b93e, 0x3be836bc,
    0x3c249d59, 0x3c635eba, 0x3c66d2df, 0x3c7c5754, 0x3d67ac02, 0x3e25376e, 0x3eb76414, 0x3eb96fa7,
    0x3f365150, 0x4057bae2, 0x413346cb, 0x414bad43, 0x417f799e, 0x4306f206, 0x4367ad8a, 0x4618e832,
    0x4900f818, 0x490f9623, 0x49910cf9, 0x4b4100c1
  };
  for (unsigned i = 0; i < sizeof near / sizeof *near; i++) {
    float x = ext_f32(near[i]);
    EXT1(32, mathri_dawsonf_cr, ref_dawson, EXT_CR, x, x, 1);
    EXT1(32, mathri_dawsonf_cr, ref_dawson, EXT_CR, -x, -x, 1);
    EXT1IN(32, mathri_dawsonf_in, ref_dawson, x, x, 1);
    EXT1IN(32, mathri_dawsonf_in, ref_dawson, -x, -x, 1);
  }
  for (int k = -149; k < 128; k++) {
    float x = ldexpf(1, k);
    EXT1(32, mathri_dawsonf_cr, ref_dawson, EXT_CR, x, x, 1);
    EXT1(32, mathri_dawsonf_cr, ref_dawson, EXT_CR, -x, -x, 1);
    EXT1IN(32, mathri_dawsonf_in, ref_dawson, x, x, 1);
    EXT1IN(32, mathri_dawsonf_in, ref_dawson, -x, -x, 1);
  }
  EXT1V(32, mathri_dawsonf_p0, ref_dawson, 0, -12.0f, 12.0f, NN);
  EXT1V(32, mathri_dawsonf_p0, ref_dawson, 0, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  EXT1V(32, mathri_dawsonf_p5, ref_dawson, 5, -0x1.fffffep127f, 0x1.fffffep127f, NN / 8);
  /* the ends of the program's branches */
  static const float w[] = {0x1p-149f, 0x1p-126f, 0x1p-13f, 0.4375f, 0.5f, 10.0625f, 0x1p24f, 0x1p126f, 0x1p127f};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++) {
    EXT1(32, mathri_dawsonf_cr, ref_dawson, EXT_CR, nextafterf(w[i], 0), nextafterf(w[i], INFINITY), 6);
    EXT1(32, mathri_dawsonf_cr, ref_dawson, EXT_CR, nextafterf(-w[i], -INFINITY), nextafterf(-w[i], 0), 6);
  }
  EXT_BITS(mathri_dawsonf_cr(NAN), NAN);
  EXT_BITS(mathri_dawsonf_cr(INFINITY), 0.0);
  EXT_BITS(mathri_dawsonf_cr(-INFINITY), -0.0);
  EXT_BITS(mathri_dawsonf_cr(0.0f), 0.0);
  EXT_BITS(mathri_dawsonf_cr(-0.0f), -0.0);
  EXT_BITS(mathri_dawsonf_in(NAN).lo, NAN);
  EXT_BITS(mathri_dawsonf_in(NAN).hi, NAN);
  EXT_BITS(mathri_dawsonf_in(INFINITY).lo, 0.0);
  EXT_BITS(mathri_dawsonf_in(INFINITY).hi, 0.0);
  EXT_BITS(mathri_dawsonf_in(-INFINITY).lo, -0.0);
  EXT_BITS(mathri_dawsonf_in(-INFINITY).hi, -0.0);
  EXT_BITS(mathri_dawsonf_in(-0.0f).lo, -0.0);
  EXT_BITS(mathri_dawsonf_in(-0.0f).hi, -0.0);

  /* binary64 */
  EXT1V(64, mathri_dawson_p4, ref_dawson, 4, -12.0, 12.0, NN / 2);
  EXT1V(64, mathri_dawson_p4, ref_dawson, 4, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, NN / 2);
  EXT1V(64, mathri_dawson_p4, ref_dawson, 4, 0.4375, 10.0625, NN / 2);
  EXT1V(64, mathri_dawson_p4, ref_dawson, 4, 0x1p1018, 0x1.fffffffffffffp1023, NN / 4);
  EXT1(64, mathri_dawson_p12, ref_dawson, 12, -12.0, 12.0, NN / 8);
  static const double d[] = {0x1p-1074, 0x1p-1022, 0x1p-27, 0.4375, 0.5, 1.0, 10.0625, 0x1p30, 0x1p1021, 0x1p1022};
  for (unsigned i = 0; i < sizeof d / sizeof *d; i++) {
    EXT1(64, mathri_dawson_p4, ref_dawson, 4, nextafter(d[i], 0), nextafter(d[i], INFINITY), 6);
    EXT1(64, mathri_dawson_p4, ref_dawson, 4, nextafter(-d[i], -INFINITY), nextafter(-d[i], 0), 6);
  }
  /* the ends of every cell */
  for (int q = 7; q <= 161; q++)
    EXT1(64, mathri_dawson_p4, ref_dawson, 4, nextafter(q / 16.0, 0), nextafter(q / 16.0, INFINITY), 4);
  EXT_BITS(mathri_dawson_p4((double)NAN), NAN);
  EXT_BITS(mathri_dawson_p4((double)INFINITY), 0.0);
  EXT_BITS(mathri_dawson_p4(-(double)INFINITY), -0.0);
  EXT_BITS(mathri_dawson_p4(0.0), 0.0);
  EXT_BITS(mathri_dawson_p4(-0.0), -0.0);
  return ext_done();
}
