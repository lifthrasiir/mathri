/* `softmax2f` and `softmax2`, `e^x/(e^x + e^y)`, against MPFR (tests/ext.h). */
#include "ext.h"

/* The SPMD versions, on L pairs at a time (tests/ext.h has them for one argument only). */
#define LANES(bits, L, fn, ref, lo, hi, lo2, hi2, n) do { \
    EXT_VARS(bits); \
    for (long i = 4; i < (n); i += L) { \
      mathri_f##bits##x##L a, b, y; \
      for (int k = 0; k < L; k++) { \
        a[k] = (EXT_T##bits)ext_input(bits, i + k, lo, hi); \
        b[k] = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2) | 2, lo2, hi2); \
      } \
      EXT_MODES(y = fn##_x##L(a, b); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, a[k], MPFR_RNDN); mpfr_set_d(ext_z, b[k], MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
          ext_one(#fn "_x" #L, bits, 0, ext_m, a[k], b[k], y[k], ext_v); }) \
    } \
    EXT_FREE; \
  } while (0)

/* 1/(1 + e^(y - x)); y - x is exact at 2300 bits, and beyond +-2^40 the exponential is too large
 * or too small to matter. */
static void ref_softmax2(mpfr_t r, const mpfr_t x, const mpfr_t y) {
  mpfr_t d;
  mpfr_init2(d, 2300);
  mpfr_sub(d, y, x, MPFR_RNDN);
  if (mpfr_cmp_d(d, 0x1p40) > 0) mpfr_set_d(d, 0x1p40, MPFR_RNDN);
  if (mpfr_cmp_d(d, -0x1p40) < 0) mpfr_set_d(d, -0x1p40, MPFR_RNDN);
  mpfr_exp(r, d, MPFR_RNDN);
  mpfr_add_ui(r, r, 1, MPFR_RNDN);
  mpfr_ui_div(r, 1, r, MPFR_RNDN);
  mpfr_clear(d);
}

int main(void) {
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, -0x1.fffffep127, 0x1.fffffep127, -0x1.fffffep127, 0x1.fffffep127, 100000);
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, -100, 100, -100, 100, 150000);
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, -1, 1, -1, 1, 50000);
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, -52, -50, 50, 55, 50000); /* subnormal results */
  EXT2(32, mathri_softmax2f_p0, ref_softmax2, 0, 0x1p20, 0x1.0001p20, 0x1p20, 0x1.0001p20, 20000);
  LANES(32, 4, mathri_softmax2f_p0, ref_softmax2, -100, 100, -100, 100, 40000);
  LANES(32, 8, mathri_softmax2f_p0, ref_softmax2, -100, 100, -100, 100, 40000);
  LANES(32, 16, mathri_softmax2f_p0, ref_softmax2, -100, 100, -100, 100, 40000);
  EXT2(64, mathri_softmax2_p0, ref_softmax2, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 50000);
  EXT2(64, mathri_softmax2_p0, ref_softmax2, 0, -800, 800, -800, 800, 100000);
  EXT2(64, mathri_softmax2_p0, ref_softmax2, 0, -1, 1, -1, 1, 100000);
  EXT2(64, mathri_softmax2_p0, ref_softmax2, 0, -373, -350, 340, 373, 100000); /* subnormal results, the shift */
  EXT2(64, mathri_softmax2_p0, ref_softmax2, 0, -0x1p-55, 0x1p-55, -0x1p-55, 0x1p-55, 50000); /* m - M near -2^-70 */
  EXT2(64, mathri_softmax2_p0, ref_softmax2, 0, 0x1p60, 0x1.00000000001p60, 0x1p60, 0x1.00000000001p60, 50000); /* the 2Sum's end */
  EXT2(64, mathri_softmax2_p0, ref_softmax2, 0, 0x1.ffffffffffff0p1023, 0x1.fffffffffffffp1023, 0x1.ffffffffffff0p1023, 0x1.fffffffffffffp1023, 2000);
  LANES(64, 2, mathri_softmax2_p0, ref_softmax2, -400, 400, -400, 400, 40000);
  LANES(64, 4, mathri_softmax2_p0, ref_softmax2, -400, 400, -400, 400, 40000);
  LANES(64, 8, mathri_softmax2_p0, ref_softmax2, -400, 400, -400, 400, 40000);
  static const float v[] = {0.0f, -0.0f, 1.0f, -3.5f, 0x1p-149f, 0x1.fffffep127f, -0x1.fffffep127f};
#define SPECIAL(fn) do { \
    for (size_t i = 0; i < sizeof v / sizeof *v; i++) { \
      EXT_BITS(fn(INFINITY, v[i]), 1.0); \
      EXT_BITS(fn(v[i], INFINITY), 0.0); \
      EXT_BITS(fn(-INFINITY, v[i]), 0.0); \
      EXT_BITS(fn(v[i], -INFINITY), 1.0); \
      EXT_BITS(fn(NAN, v[i]), NAN); \
      EXT_BITS(fn(v[i], NAN), NAN); \
    } \
    EXT_BITS(fn(INFINITY, -INFINITY), 1.0); \
    EXT_BITS(fn(-INFINITY, INFINITY), 0.0); \
    EXT_BITS(fn(INFINITY, INFINITY), NAN); \
    EXT_BITS(fn(-INFINITY, -INFINITY), NAN); \
    EXT_BITS(fn(NAN, INFINITY), NAN); \
    EXT_BITS(fn(-INFINITY, NAN), NAN); \
    EXT_BITS(fn(NAN, NAN), NAN); \
  } while (0)
  SPECIAL(mathri_softmax2f_p0);
  SPECIAL(mathri_softmax2_p0);
  return ext_done();
}
