/* sincpif and sincpi, sin(pi x)/(pi x), against MPFR (tests/ext.h). */
#include "ext.h"

/* sin(pi x)/(pi x), 1 at 0, 0 at the other integers: x - k is exact, k the nearest integer. */
static void ref(mpfr_t y, const mpfr_t x) {
  if (mpfr_zero_p(x)) { mpfr_set_ui(y, 1, MPFR_RNDN); return; }
  if (mpfr_integer_p(x)) { mpfr_set_zero(y, 1); return; }
  mpfr_t pi, k, r;
  mpfr_inits2(mpfr_get_prec(y) + 100, pi, k, r, (mpfr_ptr)0);
  mpfr_const_pi(pi, MPFR_RNDN);
  mpfr_rint(k, x, MPFR_RNDN);
  mpfr_sub(r, x, k, MPFR_RNDN);
  mpfr_mul(r, r, pi, MPFR_RNDN);
  mpfr_sin(r, r, MPFR_RNDN);
  mpfr_div_ui(k, k, 2, MPFR_RNDN);
  if (!mpfr_integer_p(k)) mpfr_neg(r, r, MPFR_RNDN);
  mpfr_mul(pi, pi, x, MPFR_RNDN);
  mpfr_div(y, r, pi, MPFR_RNDN);
  mpfr_clears(pi, k, r, (mpfr_ptr)0);
}

static void f32(void) {
  EXT1V(32, mathri_sincpif_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 400000);
  EXT1V(32, mathri_sincpif_p0, ref, 0, -10, 10, 400000);
  EXT1V(32, mathri_sincpif_p0, ref, 0, -0x1p-15, 0x1p-15, 100000);
  EXT1V(32, mathri_sincpif_p0, ref, 0, -0x1p25, 0x1p25, 100000);
  EXT1(32, mathri_sincpif_p1, ref, 1, -20, 20, 20000);
  EXT1V(32, mathri_sincpif_cr, ref, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, 400000);
  EXT1V(32, mathri_sincpif_cr, ref, EXT_CR, -10, 10, 400000);
  EXT1V(32, mathri_sincpif_cr, ref, EXT_CR, -0x1p-12, 0x1p-12, 100000);
  EXT1V(32, mathri_sincpif_cr, ref, EXT_CR, -0x1p25, 0x1p25, 100000);
  EXT1IN(32, mathri_sincpif_in, ref, -0x1.fffffep127, 0x1.fffffep127, 400000);
  EXT1IN(32, mathri_sincpif_in, ref, -10, 10, 400000);
  EXT1IN(32, mathri_sincpif_in, ref, -0x1p-12, 0x1p-12, 100000);
  EXT1IN(32, mathri_sincpif_in, ref, -0x1p25, 0x1p25, 100000);
  EXT_BITS(mathri_sincpif_cr(-0.0f), 1.0);
  EXT_BITS(mathri_sincpif_cr(-INFINITY), 0.0);
  EXT_BITS(mathri_sincpif_cr(NAN), NAN);
  EXT_BITS(mathri_sincpif_in(-0.0f).lo, 1.0);
  EXT_BITS(mathri_sincpif_in(-0.0f).hi, 1.0);
  EXT_BITS(mathri_sincpif_in(-INFINITY).lo, 0.0);
  EXT_BITS(mathri_sincpif_in(NAN).hi, NAN);
  EXT_BITS(mathri_sincpif_p0(0.0f), 1.0);
  EXT_BITS(mathri_sincpif_p0(-0.0f), 1.0);
  EXT_BITS(mathri_sincpif_p0(INFINITY), 0.0);
  EXT_BITS(mathri_sincpif_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_sincpif_p0(NAN), NAN);
  for (int i = 1; i < 1000; i++) {
    EXT_BITS(fabsf(mathri_sincpif_p0((float)i)), 0.0);
    EXT_BITS(fabsf(mathri_sincpif_p0(-(float)i * 65537.0f)), 0.0);
  }
}

static void f64(void) {
  EXT1V(64, mathri_sincpi_p0, ref, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 200000);
  EXT1V(64, mathri_sincpi_p0, ref, 0, -10, 10, 300000);
  EXT1V(64, mathri_sincpi_p0, ref, 0, -0x1p-24, 0x1p-24, 100000);
  EXT1V(64, mathri_sincpi_p0, ref, 0, -0x1p53, 0x1p53, 200000);
  EXT1(64, mathri_sincpi_p1, ref, 1, -20, 20, 20000);
  EXT_BITS(mathri_sincpi_p0(0.0), 1.0);
  EXT_BITS(mathri_sincpi_p0(-0.0), 1.0);
  EXT_BITS(mathri_sincpi_p0(INFINITY), 0.0);
  EXT_BITS(mathri_sincpi_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_sincpi_p0(NAN), NAN);
  for (int i = 1; i < 1000; i++) {
    EXT_BITS(fabs(mathri_sincpi_p0((double)i)), 0.0);
    EXT_BITS(fabs(mathri_sincpi_p0(-(double)i * 0x1.0001p40)), 0.0);
  }
}

int main(void) {
  f32();
  f64();
  return ext_done();
}
