/* shi(x) = ∫₀ˣ sinh(t)/t dt, against Σ_k x^(2k+1)/((2k+1)(2k+1)!) in MPFR (positive terms). Beyond
 * |x| = 200, where the result overflows binary32 by far, against ±2^2000. */
#include "ext.h"

static void ref_shi(mpfr_t y, const mpfr_t x) {
  mpfr_t a, p, s, t;
  if (mpfr_zero_p(x)) { mpfr_set(y, x, MPFR_RNDN); return; }
  mpfr_prec_t prec = mpfr_get_prec(y);
  mpfr_inits2(prec, a, p, s, t, (mpfr_ptr)0);
  if (mpfr_cmpabs(x, (mpfr_set_ui(t, 200, MPFR_RNDN), t)) > 0) {
    mpfr_set_ui_2exp(y, 1, 2000, MPFR_RNDN);
    mpfr_setsign(y, y, mpfr_signbit(x), MPFR_RNDN);
  } else {
    mpfr_sqr(a, x, MPFR_RNDN);
    mpfr_set(p, x, MPFR_RNDN); /* x^(2k+1)/(2k+1)! */
    mpfr_set_zero(s, 1);
    for (int k = 0;; k++) {
      mpfr_div_ui(t, p, 2 * k + 1, MPFR_RNDN);
      mpfr_add(s, s, t, MPFR_RNDN);
      if (mpfr_cmp_ui(a, 4L * k * k) < 0 && mpfr_get_exp(t) < mpfr_get_exp(s) - (long)prec) break;
      mpfr_mul(p, p, a, MPFR_RNDN);
      mpfr_div_ui(p, p, (2 * k + 2) * (2 * k + 3), MPFR_RNDN);
    }
    mpfr_set(y, s, MPFR_RNDN);
  }
  mpfr_clears(a, p, s, t, (mpfr_ptr)0);
}

#define NN 60000

int main(void) {
  EXT1V(32, mathri_shif_p0, ref_shi, 0, -12.0f, 12.0f, NN);
  EXT1V(32, mathri_shif_p0, ref_shi, 0, 11.0f, 95.0f, NN);
  EXT1V(32, mathri_shif_p0, ref_shi, 0, -95.0f, -11.0f, NN);
  EXT1V(32, mathri_shif_p0, ref_shi, 0, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  EXT1V(32, mathri_shif_p5, ref_shi, 5, -0x1.fffffep127f, 0x1.fffffep127f, NN / 8);
  /* the ends of the program's branches */
  static const float w[] = {0x1p-149f, 0x1p-126f, 1.0f, 12.0f, 0x1.77ccaap+6f, 0x1p7f, 0x1p127f};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++) {
    EXT1(32, mathri_shif_p0, ref_shi, 0, nextafterf(w[i], 0), nextafterf(w[i], INFINITY), 6);
    EXT1(32, mathri_shif_p0, ref_shi, 0, nextafterf(-w[i], -INFINITY), nextafterf(-w[i], 0), 6);
  }
  EXT_BITS(mathri_shif_p0(NAN), NAN);
  EXT_BITS(mathri_shif_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_shif_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_shif_p0(0.0f), 0.0);
  EXT_BITS(mathri_shif_p0(-0.0f), -0.0);
  return ext_done();
}
