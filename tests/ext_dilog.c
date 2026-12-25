/* dilogf (docs/dilogf.md) against MPFR's mpfr_li2 (the real part of Li2), tests/ext.h. */
#include "ext.h"

/* The reference: mpfr_li2 at 200 more bits, for the zero 12.595...; above 2^10 through the inversion
 * Li2(x) = pi^2/3 - log(x)^2/2 - Li2(1/x), and below -2^10 through its twin. */
static void ref_dilog(mpfr_t y, const mpfr_t x) {
  mpfr_t a, b, c;
  mpfr_inits2(mpfr_get_prec(y) + 200, a, b, c, (mpfr_ptr)0);
  if (mpfr_zero_p(x) || !mpfr_number_p(x) || mpfr_get_exp(x) <= 10) {
    mpfr_li2(a, x, MPFR_RNDN);
  } else {
    mpfr_ui_div(a, 1, x, MPFR_RNDN); mpfr_li2(b, a, MPFR_RNDN);
    mpfr_abs(a, x, MPFR_RNDN); mpfr_log(a, a, MPFR_RNDN); mpfr_sqr(a, a, MPFR_RNDN);
    mpfr_div_2ui(a, a, 1, MPFR_RNDN); mpfr_add(b, b, a, MPFR_RNDN);
    mpfr_const_pi(c, MPFR_RNDN); mpfr_sqr(c, c, MPFR_RNDN);
    if (mpfr_sgn(x) > 0) mpfr_div_ui(c, c, 3, MPFR_RNDN); else mpfr_div_si(c, c, -6, MPFR_RNDN);
    mpfr_sub(a, c, b, MPFR_RNDN);
  }
  mpfr_set(y, a, MPFR_RNDN);
  mpfr_clears(a, b, c, (mpfr_ptr)0);
}

#define N 60000
#define MAXF 0x1.fffffep127
#define MINF 0x1p-149

int main(void) {
  EXT1V(32, mathri_dilogf_p0, ref_dilog, 0, -MAXF, MAXF, N);
  EXT1V(32, mathri_dilogf_p0, ref_dilog, 0, -4, 4, N);
  EXT1V(32, mathri_dilogf_p0, ref_dilog, 0, 0.5, 2, N);
  EXT1V(32, mathri_dilogf_p0, ref_dilog, 0, 2, 20, N);
  /* around the ends of the ranges, 1 and the zero 12.59517... */
  EXT1(32, mathri_dilogf_p0, ref_dilog, 0, 12.595, 12.5954, 2000);
  EXT1(32, mathri_dilogf_p0, ref_dilog, 0, 0.99999, 1.00001, 2000);
  EXT1(32, mathri_dilogf_p0, ref_dilog, 0, 0.49999, 0.50001, 2000);
  EXT1(32, mathri_dilogf_p0, ref_dilog, 0, 1.9999, 2.0001, 2000);
  EXT1(32, mathri_dilogf_p0, ref_dilog, 0, -2.0001, -1.9999, 2000);
  EXT1(32, mathri_dilogf_p0, ref_dilog, 0, -1.0001, -0.9999, 2000);
  EXT1(32, mathri_dilogf_p0, ref_dilog, 0, -0.50001, -0.49999, 2000);
  EXT1(32, mathri_dilogf_p0, ref_dilog, 0, MINF, 200 * MINF, 400);
  EXT_BITS(mathri_dilogf_p0(0.f), 0.0); EXT_BITS(mathri_dilogf_p0(-0.f), -0.0);
  EXT_BITS(mathri_dilogf_p0(INFINITY), -INFINITY); EXT_BITS(mathri_dilogf_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_dilogf_p0(NAN), NAN);
  EXT_BITS(mathri_dilogf_p0(1.f), 0x1.a51a66p+0);
  return ext_done();
}
