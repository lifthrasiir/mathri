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
  EXT1V(32, mathri_dawsonf_p0, ref_dawson, 0, -12.0f, 12.0f, NN);
  EXT1V(32, mathri_dawsonf_p0, ref_dawson, 0, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  EXT1V(32, mathri_dawsonf_p5, ref_dawson, 5, -0x1.fffffep127f, 0x1.fffffep127f, NN / 8);
  /* the ends of the program's branches */
  static const float w[] = {0x1p-149f, 0x1p-126f, 0x1p-13f, 0.4375f, 0.5f, 10.0625f, 0x1p24f, 0x1p126f, 0x1p127f};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++) {
    EXT1(32, mathri_dawsonf_p0, ref_dawson, 0, nextafterf(w[i], 0), nextafterf(w[i], INFINITY), 6);
    EXT1(32, mathri_dawsonf_p0, ref_dawson, 0, nextafterf(-w[i], -INFINITY), nextafterf(-w[i], 0), 6);
  }
  EXT_BITS(mathri_dawsonf_p0(NAN), NAN);
  EXT_BITS(mathri_dawsonf_p0(INFINITY), 0.0);
  EXT_BITS(mathri_dawsonf_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_dawsonf_p0(0.0f), 0.0);
  EXT_BITS(mathri_dawsonf_p0(-0.0f), -0.0);
  return ext_done();
}
