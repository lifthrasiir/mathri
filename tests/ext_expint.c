/* expint(x) = Ei(x), against mpfr_eint. */
#include "ext.h"

static void ref_expint(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_inf(y, -1); return; }
  if (mpfr_cmp_si(x, 1000) > 0) { mpfr_set_ui_2exp(y, 1, 1400, MPFR_RNDN); return; } /* overflows */
  if (mpfr_cmp_si(x, -1000) < 0) { mpfr_set_si_2exp(y, -1, -1400, MPFR_RNDN); return; } /* underflows */
  mpfr_eint(y, x, MPFR_RNDN);
}

#define NN 12000

int main(void) {
  EXT1V(32, mathri_expintf_p0, ref_expint, 0, 0x1p-149f, 0.25f, NN);
  EXT1V(32, mathri_expintf_p0, ref_expint, 0, 0.25f, 0.5f, NN);
  EXT1V(32, mathri_expintf_p0, ref_expint, 0, 0.3725f, 0.37251f, NN);
  EXT1V(32, mathri_expintf_p0, ref_expint, 0, 0.5f, 13.0f, NN);
  EXT1V(32, mathri_expintf_p0, ref_expint, 0, 11.0f, 95.0f, NN);
  EXT1V(32, mathri_expintf_p0, ref_expint, 0, -130.0f, -0.25f, NN);
  EXT1V(32, mathri_expintf_p0, ref_expint, 0, -0x1.fffffep127f, 0x1.fffffep127f, NN);
  EXT1V(32, mathri_expintf_p5, ref_expint, 5, -0x1.fffffep127f, 0x1.fffffep127f, NN / 8);
  /* the ends of the program's branches and of the range, and the zero */
  static const float w[] = {0x1p-149f, 0x1p-126f, 0.25f, 0x1.7d7294p-2f, 0.5f, 1.0f, 4.0f, 12.0f,
                            0x1.74fd2p+6f, 0x1.8d741ap+6f, 0x1p7f, 0x1p127f};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++) {
    EXT1(32, mathri_expintf_p0, ref_expint, 0, i ? nextafterf(w[i], 0) : w[i], nextafterf(w[i], INFINITY), 6);
    EXT1(32, mathri_expintf_p0, ref_expint, 0, nextafterf(-w[i], -INFINITY), i ? nextafterf(-w[i], 0) : -w[i], 6);
  }
  EXT_BITS(mathri_expintf_p0(NAN), NAN);
  EXT_BITS(mathri_expintf_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_expintf_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_expintf_p0(0.0f), -INFINITY);
  EXT_BITS(mathri_expintf_p0(-0.0f), -INFINITY);
  return ext_done();
}
