/* sincf and sinc, sin(x)/x, against MPFR (tests/ext.h). */
#include "ext.h"

/* sin(x)/x, 1 at 0. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_ui(y, 1, MPFR_RNDN); return; }
  mpfr_sin(y, x, MPFR_RNDN);
  mpfr_div(y, y, x, MPFR_RNDN);
}

static void f32(void) {
  EXT1V(32, mathri_sincf_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 400000);
  EXT1V(32, mathri_sincf_p0, ref, 0, -10, 10, 400000);
  EXT1V(32, mathri_sincf_p0, ref, 0, -0x1p-13, 0x1p-13, 100000);
  EXT1(32, mathri_sincf_p1, ref, 1, -20, 20, 20000);
  EXT_BITS(mathri_sincf_p0(0.0f), 1.0);
  EXT_BITS(mathri_sincf_p0(-0.0f), 1.0);
  EXT_BITS(mathri_sincf_p0(INFINITY), 0.0);
  EXT_BITS(mathri_sincf_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_sincf_p0(NAN), NAN);
}

static void f64(void) {
  EXT1V(64, mathri_sinc_p0, ref, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 300000);
  EXT1V(64, mathri_sinc_p0, ref, 0, -10, 10, 300000);
  EXT1V(64, mathri_sinc_p0, ref, 0, -0x1p-24, 0x1p-24, 100000);
  EXT1V(64, mathri_sinc_p0, ref, 0, 0x1p300, 0x1p500, 60000);
  EXT1V(64, mathri_sinc_p0, ref, 0, 0x1p950, 0x1.fffffffffffffp1023, 100000);
  EXT1(64, mathri_sinc_p1, ref, 1, -20, 20, 20000);
  EXT_BITS(mathri_sinc_p0(0.0), 1.0);
  EXT_BITS(mathri_sinc_p0(-0.0), 1.0);
  EXT_BITS(mathri_sinc_p0(INFINITY), 0.0);
  EXT_BITS(mathri_sinc_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_sinc_p0(NAN), NAN);
  /* next to the multiples of pi, where sin x is smallest: the binary64 nearest k pi, and its neighbours */
  mpfr_t p, q;
  mpfr_inits2(1400, p, q, (mpfr_ptr)0);
  mpfr_const_pi(p, MPFR_RNDN);
  for (int i = 0; i < 60000; i++) {
    mpfr_set_d(q, ext_input(64, 2 * (long)i + 2, 1, 0x1p1022), MPFR_RNDN);
    mpfr_div(q, q, p, MPFR_RNDN);
    mpfr_rint(q, q, MPFR_RNDN);
    if (mpfr_zero_p(q)) mpfr_set_ui(q, 1, MPFR_RNDN);
    mpfr_mul(q, q, p, MPFR_RNDN);
    double x = mpfr_get_d(q, MPFR_RNDN);
    EXT1(64, mathri_sinc_p0, ref, 0, nextafter(x, 0), nextafter(x, INFINITY), 3);
    EXT1(64, mathri_sinc_p0, ref, 0, x, x, 1);
  }
  mpfr_clears(p, q, (mpfr_ptr)0);
  EXT1(64, mathri_sinc_p0, ref, 0, 0x1.6ac5b262ca1ffp849, 0x1.6ac5b262ca1ffp849, 1);
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
