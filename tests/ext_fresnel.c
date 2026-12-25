/* fresnel_sf and fresnel_cf against MPFR (tests/ext.h). With k = pi/2, S(x) = sum (-1)^n k^(2n+1)
 * x^(4n+3)/((2n+1)!(4n+3)) and C(x) = sum (-1)^n k^(2n) x^(4n+1)/((2n)!(4n+1)) for |x| < 12, where
 * the largest term is about e^(k x^2) < 2^327: the temporaries have 800 bits. From 12 on, the
 * asymptotic series of the auxiliary functions f = 1/(pi x)*(1 - 3/w + 105/w^2 - ...) and
 * g = 1/(pi^2 x^3)*(1 - 15/w + ...), w = (pi x^2)^2, up to their least term, below 2^-300, or to
 * 2^-800 of the first; the products of odd numbers are (4n-1)!! and (4n+1)!!. */
#include "ext.h"

static void ref_f(mpfr_t y, const mpfr_t x0, int c) {
  int sg = mpfr_sgn(x0);
  if (!sg) { mpfr_set(y, x0, MPFR_RNDN); return; }
  mpfr_t x, k, z, t, u, s, f, g;
  mpfr_inits2(800, x, k, z, t, u, s, f, g, (mpfr_ptr)0);
  mpfr_abs(x, x0, MPFR_RNDN);
  mpfr_const_pi(k, MPFR_RNDN);
  mpfr_div_2ui(k, k, 1, MPFR_RNDN);
  mpfr_sqr(z, x, MPFR_RNDN);
  mpfr_mul(z, z, k, MPFR_RNDN); /* theta = k x^2, rounded only here */
  if (mpfr_cmp_ui(x, 12) < 0) {
    mpfr_set(t, x, MPFR_RNDN); /* x theta^m/m! */
    mpfr_set_zero(s, 1);
    for (unsigned long m = 0;; m++) {
      if (m) { mpfr_mul(t, t, z, MPFR_RNDN); mpfr_div_ui(t, t, m, MPFR_RNDN); }
      if ((int)(m & 1) != c) { /* odd m for S, even for C */
        mpfr_div_ui(u, t, 2 * m + 1, MPFR_RNDN);
        if (m & 2) mpfr_sub(s, s, u, MPFR_RNDN); else mpfr_add(s, s, u, MPFR_RNDN);
        if (mpfr_cmp_ui(z, m / 2) < 0 && mpfr_get_exp(u) < mpfr_get_exp(s) - 800) break;
      }
    }
  } else if (mpfr_get_exp(x) > 420) {
    mpfr_set_ui_2exp(s, 1, -1, MPFR_RNDN);
  } else {
    mpfr_mul_2ui(u, z, 1, MPFR_RNDN); /* pi x^2 */
    mpfr_set_ui(t, 1, MPFR_RNDN);
    mpfr_set_ui(f, 1, MPFR_RNDN);
    mpfr_set_zero(g, 1);
    mpfr_exp_t last = 1;
    for (unsigned long m = 1;; m++) { /* t = (2m-1)!!/(pi x^2)^m */
      mpfr_mul_ui(t, t, 2 * m - 1, MPFR_RNDN);
      mpfr_div(t, t, u, MPFR_RNDN);
      if (mpfr_get_exp(t) < -800 || (m > 8 && mpfr_get_exp(t) > last)) break;
      last = mpfr_get_exp(t);
      mpfr_ptr p = m & 1 ? g : f;
      if (m & 2) mpfr_sub(p, p, t, MPFR_RNDN); else mpfr_add(p, p, t, MPFR_RNDN);
    }
    mpfr_mul(t, x, k, MPFR_RNDN);
    mpfr_mul_2ui(t, t, 1, MPFR_RNDN); /* pi x */
    mpfr_div(f, f, t, MPFR_RNDN);
    mpfr_div(g, g, t, MPFR_RNDN);
    /* theta mod 2 pi through x^2 mod 4, exactly */
    mpfr_sqr(z, x, MPFR_RNDN);
    mpfr_set_ui(u, 4, MPFR_RNDN);
    mpfr_fmod(z, z, u, MPFR_RNDN);
    mpfr_mul(z, z, k, MPFR_RNDN);
    mpfr_sin_cos(t, u, z, MPFR_RNDN);
    if (c) { mpfr_mul(f, f, t, MPFR_RNDN); mpfr_mul(g, g, u, MPFR_RNDN); mpfr_sub(s, f, g, MPFR_RNDN); }
    else { mpfr_mul(f, f, u, MPFR_RNDN); mpfr_mul(g, g, t, MPFR_RNDN); mpfr_add(s, f, g, MPFR_RNDN); mpfr_neg(s, s, MPFR_RNDN); }
    mpfr_set_ui_2exp(t, 1, -1, MPFR_RNDN);
    mpfr_add(s, s, t, MPFR_RNDN);
  }
  mpfr_set(y, s, MPFR_RNDN);
  if (sg < 0) mpfr_neg(y, y, MPFR_RNDN);
  mpfr_clears(x, k, z, t, u, s, f, g, (mpfr_ptr)0);
}
static void ref_s(mpfr_t y, const mpfr_t x) { ref_f(y, x, 0); }
static void ref_c(mpfr_t y, const mpfr_t x) { ref_f(y, x, 1); }

#define ALL(fn, ref) \
  EXT1V(32, fn, ref, 0, -9.f, 9.f, 20000); \
  EXT1V(32, fn, ref, 0, -1.f, 1.f, 10000); \
  EXT1V(32, fn, ref, 0, 7.9f, 14.f, 4000); \
  EXT1V(32, fn, ref, 0, -0x1.8p24f, 0x1.8p24f, 20000); \
  EXT1V(32, fn, ref, 0, -0x1.fffffep127f, 0x1.fffffep127f, 20000); \
  EXT1(32, fn, ref, 0, -0x1p-125f, 0x1p-125f, 4000); \
  EXT_BITS(fn(inf), 0.5); EXT_BITS(fn(-inf), -0.5); EXT_BITS(fn(zero), 0.0); \
  EXT_BITS(fn(-zero), -0.0); EXT_BITS(fn(NAN), NAN)

int main(void) {
  volatile float inf = INFINITY, zero = 0.f;
  ALL(mathri_fresnel_sf_p0, ref_s);
  ALL(mathri_fresnel_cf_p0, ref_c);
  EXT1(32, mathri_fresnel_sf_p5, ref_s, 5, -30.f, 30.f, 2000);
  EXT1(32, mathri_fresnel_cf_p5, ref_c, 5, -30.f, 30.f, 2000);
  return ext_done();
}
