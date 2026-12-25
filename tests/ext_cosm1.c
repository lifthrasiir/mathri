/* cosm1f, cos(x) - 1, against MPFR (tests/ext.h). */
#include "ext.h"

/* cos(x) - 1 from the definition, with the bits the subtraction cancels added. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (!mpfr_number_p(x)) { mpfr_set_nan(y); return; }
  if (mpfr_zero_p(x)) { mpfr_set_zero(y, 1); return; }
  long e = mpfr_get_exp(x);
  mpfr_t c;
  mpfr_init2(c, 420 + (e < 0 ? -2 * e : 0));
  mpfr_cos(c, x, MPFR_RNDN);
  mpfr_sub_ui(c, c, 1, MPFR_RNDN);
  mpfr_set(y, c, MPFR_RNDN);
  mpfr_clear(c);
}

static void f32(void) {
  EXT1V(32, mathri_cosm1f_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 400000);
  EXT1V(32, mathri_cosm1f_p0, ref, 0, -10, 10, 400000);
  EXT1V(32, mathri_cosm1f_p0, ref, 0, -0x1p-70, 0x1p-70, 100000);
  EXT1(32, mathri_cosm1f_p1, ref, 1, -20, 20, 20000);
  EXT_BITS(mathri_cosm1f_p0(0.0f), 0.0);
  EXT_BITS(mathri_cosm1f_p0(-0.0f), 0.0);
  EXT_BITS(mathri_cosm1f_p0(INFINITY), NAN);
  EXT_BITS(mathri_cosm1f_p0(-INFINITY), NAN);
  EXT_BITS(mathri_cosm1f_p0(NAN), NAN);
}

int main(void) {
  f32();
  return ext_done();
}
