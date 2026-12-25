/* i0f and i1f (docs/besseli.md) against the power series summed in MPFR: tests/ext.h. */
#include "ext.h"

/* I_nu(x), nu = 0 or 1, by the series (all its terms have the sign of the first); past |x| = 200, far
 * into the overflow, +-2^300. */
static void ref_bessel(mpfr_t y, const mpfr_t x, unsigned nu) {
  if (!mpfr_number_p(x)) { nu ? mpfr_set(y, x, MPFR_RNDN) : mpfr_abs(y, x, MPFR_RNDN); return; }
  if (nu && mpfr_zero_p(x)) { mpfr_set(y, x, MPFR_RNDN); return; }
  if (mpfr_cmp_d(x, 200.0) > 0 || mpfr_cmp_d(x, -200.0) < 0) {
    mpfr_set_si_2exp(y, nu && mpfr_sgn(x) < 0 ? -1 : 1, 300, MPFR_RNDN);
    return;
  }
  mpfr_t z, t;
  mpfr_inits2(mpfr_get_prec(y) + 64, z, t, (mpfr_ptr)0);
  mpfr_sqr(z, x, MPFR_RNDN);
  mpfr_div_2ui(z, z, 2, MPFR_RNDN);
  if (nu) mpfr_div_2ui(t, x, 1, MPFR_RNDN); else mpfr_set_ui(t, 1, MPFR_RNDN);
  mpfr_set(y, t, MPFR_RNDN);
  for (unsigned long k = 1;; k++) {
    mpfr_mul(t, t, z, MPFR_RNDN);
    mpfr_div_ui(t, t, k * (k + nu), MPFR_RNDN);
    if (mpfr_zero_p(t)) break;
    mpfr_add(y, y, t, MPFR_RNDN);
    if (k > 110 && mpfr_get_exp(t) < mpfr_get_exp(y) - (mpfr_exp_t)mpfr_get_prec(y) - 8) break;
  }
  mpfr_clears(z, t, (mpfr_ptr)0);
}
static void ref_i0(mpfr_t y, const mpfr_t x) { ref_bessel(y, x, 0); }
static void ref_i1(mpfr_t y, const mpfr_t x) { ref_bessel(y, x, 1); }

#define FAMILY(f, ref, T) do { \
    EXT1V(32, mathri_##f##_p0, ref, 0, -92.0, 92.0, 200000); \
    EXT1V(32, mathri_##f##_p0, ref, 0, -1.0, 1.0, 100000); \
    EXT1V(32, mathri_##f##_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 40000); \
    EXT1(32, mathri_##f##_p1, ref, 1, -92.0, 92.0, 20000); \
    /* the ends of the rows and of the finite results */ \
    static const uint32_t ends[] = {0x40000000u, 0x41000000u, 0x41800000u, 0x42000000u, 0x42800000u, T}; \
    for (unsigned i = 0; i < sizeof ends / sizeof *ends; i++) { \
      float a = ext_f32(ends[i] - 300), b = ext_f32(ends[i] + 300); \
      EXT1(32, mathri_##f##_p0, ref, 0, a, b, 1000); \
      EXT1(32, mathri_##f##_p0, ref, 0, -b, -a, 1000); \
    } \
  } while (0)

int main(void) {
  FAMILY(i0f, ref_i0, 0x42b7cd32u);
  FAMILY(i1f, ref_i1, 0x42b7d002u);
  EXT_BITS(mathri_i0f_p0(0.0f), 1.0);
  EXT_BITS(mathri_i0f_p0(-0.0f), 1.0);
  EXT_BITS(mathri_i0f_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_i0f_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_i0f_p0(NAN), NAN);
  EXT_BITS(mathri_i0f_p0(ext_f32(0x42b7cd32u)), INFINITY);
  EXT_BITS(mathri_i0f_p0(-ext_f32(0x42b7cd32u)), INFINITY);
  EXT_BITS(mathri_i1f_p0(0.0f), 0.0);
  EXT_BITS(mathri_i1f_p0(-0.0f), -0.0);
  EXT_BITS(mathri_i1f_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_i1f_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_i1f_p0(NAN), NAN);
  EXT_BITS(mathri_i1f_p0(ext_f32(0x42b7d002u)), INFINITY);
  EXT_BITS(mathri_i1f_p0(-ext_f32(0x42b7d002u)), -INFINITY);
  return ext_done();
}
