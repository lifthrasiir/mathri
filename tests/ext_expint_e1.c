/* expint_e1(x) = E1(x) = ∫ₓ^∞ e^(-t)/t dt, against -mpfr_eint(-x). */
#include "ext.h"

static void ref_expint_e1(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_inf(y, 1); return; }
  if (mpfr_signbit(x)) { mpfr_set_nan(y); return; }
  if (mpfr_cmp_ui(x, 1000) > 0) { mpfr_set_ui_2exp(y, 1, -1400, MPFR_RNDN); return; } /* underflows */
  mpfr_t a;
  mpfr_init2(a, mpfr_get_prec(x));
  mpfr_neg(a, x, MPFR_RNDN);
  mpfr_eint(y, a, MPFR_RNDN);
  mpfr_neg(y, y, MPFR_RNDN);
  mpfr_clear(a);
}

#define NN 20000

int main(void) {
  EXT1V(32, mathri_expint_e1f_p0, ref_expint_e1, 0, 0x1p-149f, 5.0f, NN);
  EXT1V(32, mathri_expint_e1f_p0, ref_expint_e1, 0, 0.25f, 5.0f, NN);
  EXT1V(32, mathri_expint_e1f_p0, ref_expint_e1, 0, 3.0f, 130.0f, NN);
  EXT1V(32, mathri_expint_e1f_p0, ref_expint_e1, 0, 80.0f, 110.0f, NN);
  EXT1V(32, mathri_expint_e1f_p0, ref_expint_e1, 0, 0x1p-149f, 0x1.fffffep127f, NN);
  EXT1V(32, mathri_expint_e1f_p5, ref_expint_e1, 5, 0x1p-149f, 0x1.fffffep127f, NN / 8);
  /* the ends of the program's branches, and of the range */
  static const float w[] = {0x1p-149f, 0x1p-126f, 1.0f, 4.0f, 0x1.8d741ap+6f, 0x1p7f, 0x1p127f};
  for (unsigned i = 0; i < sizeof w / sizeof *w; i++)
    EXT1(32, mathri_expint_e1f_p0, ref_expint_e1, 0, i ? nextafterf(w[i], 0) : w[i], nextafterf(w[i], INFINITY), 6);
  EXT_BITS(mathri_expint_e1f_p0(NAN), NAN);
  EXT_BITS(mathri_expint_e1f_p0(INFINITY), 0.0);
  EXT_BITS(mathri_expint_e1f_p0(-INFINITY), NAN);
  EXT_BITS(mathri_expint_e1f_p0(0.0f), INFINITY);
  EXT_BITS(mathri_expint_e1f_p0(-0.0f), INFINITY);
  EXT_BITS(mathri_expint_e1f_p0(-0x1p-149f), NAN);
  EXT_BITS(mathri_expint_e1f_p0(-1.0f), NAN);
  EXT_BITS(mathri_expint_e1f_p0(-0x1.fffffep127f), NAN);
  return ext_done();
}
