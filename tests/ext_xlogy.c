/* `xlogyf` and `xlogy`, `xlogy(x, y) = x log(y)`, against MPFR (tests/ext.h). */
#include "ext.h"

/* The SPMD versions, on L pairs at a time (tests/ext.h has them for one argument only). */
#define LANES(bits, L, fn, ref, acc, lo, hi, lo2, hi2, n) do { \
    mpfr_t la, lb, lv; \
    mpfr_inits2(64, la, lb, (mpfr_ptr)0); mpfr_init2(lv, (bits) == 32 ? 400 : 2400); \
    for (long i = 4; i < (n); i += L) { \
      mathri_f##bits##x##L a, b, y; \
      for (int k = 0; k < L; k++) { \
        a[k] = (EXT_T##bits)ext_input(bits, i + k, lo, hi); \
        b[k] = (EXT_T##bits)ext_input(bits, (long)(ext_next() >> 2) | 2, lo2, hi2); \
      } \
      EXT_MODES(y = fn##_x##L(a, b); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(la, a[k], MPFR_RNDN); mpfr_set_d(lb, b[k], MPFR_RNDN); ref(lv, la, lb); \
          ext_one(#fn "_x" #L, bits, acc, ext_m, a[k], b[k], y[k], lv); }) \
    } \
    mpfr_clears(la, lb, lv, (mpfr_ptr)0); \
  } while (0)

static void ref_xlogy(mpfr_t r, const mpfr_t x, const mpfr_t y) {
  mpfr_log(r, y, MPFR_RNDN);
  mpfr_mul(r, r, x, MPFR_RNDN);
}

int main(void) {
  mpfr_set_emin(mpfr_get_emin_min());
  mpfr_set_emax(mpfr_get_emax_max());
  EXT2(32, mathri_xlogyf_p0, ref_xlogy, 0, -0x1.fffffep127, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 200000);
  EXT2(32, mathri_xlogyf_p0, ref_xlogy, 0, -10, 10, 0.5, 2, 100000);
  EXT2(32, mathri_xlogyf_p0, ref_xlogy, 0, -0x1p-120, 0x1p-120, 0x1.ffp-1, 0x1.01p0, 100000); /* subnormal results */
  EXT2(32, mathri_xlogyf_p0, ref_xlogy, 0, 0x1p120, 0x1.fffffep127, 0x1p-149, 0x1.fffffep127, 100000); /* overflow */
  LANES(32, 4, mathri_xlogyf_p0, ref_xlogy, 0, -100, 100, 0x1p-149, 0x1.fffffep127, 40000);
  LANES(32, 8, mathri_xlogyf_p0, ref_xlogy, 0, -100, 100, 0x1p-149, 0x1.fffffep127, 40000);
  LANES(32, 16, mathri_xlogyf_p0, ref_xlogy, 0, -100, 100, 0x1p-149, 0x1.fffffep127, 40000);
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 100000);
  EXT2(64, mathri_xlogy_p2, ref_xlogy, 2, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 100000);
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, -10, 10, 0.5, 2, 100000);
  EXT2(64, mathri_xlogy_p2, ref_xlogy, 2, -10, 10, 0.5, 2, 100000);
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 0x1.ffffffffff0p-1, 0x1.0000000001p0, 100000); /* y near 1 */
  EXT2(64, mathri_xlogy_p2, ref_xlogy, 2, -0x1.fffffffffffffp1023, 0x1.fffffffffffffp1023, 0x1.ffffffffff0p-1, 0x1.0000000001p0, 100000); /* y near 1 */
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, -0x1p-1000, 0x1p-1000, 0x1.ffp-1, 0x1.01p0, 100000); /* subnormal results */
  EXT2(64, mathri_xlogy_p2, ref_xlogy, 2, -0x1p-1000, 0x1p-1000, 0x1.ffp-1, 0x1.01p0, 100000); /* subnormal results */
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, 0x1p1015, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 100000); /* overflow */
  EXT2(64, mathri_xlogy_p2, ref_xlogy, 2, 0x1p1015, 0x1.fffffffffffffp1023, 0x1p-1074, 0x1.fffffffffffffp1023, 100000); /* overflow */
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, -10, 10, 0x1.fffffffp-1, 0x1.0000001p0, 100000); /* around |y - 1| = 2^-30 */
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, 0x1p399, 0x1p401, 0.25, 4, 100000); /* the scalings of x */
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, -0x1p-399, -0x1p-401, 0.25, 4, 100000);
  EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, -10, 10, 0x1p-1074, 0x1p-1021, 100000); /* subnormal y */
  LANES(64, 2, mathri_xlogy_p0, ref_xlogy, 0, -100, 100, 0x1p-1074, 0x1.fffffffffffffp1023, 40000);
  LANES(64, 2, mathri_xlogy_p2, ref_xlogy, 2, -100, 100, 0x1p-1074, 0x1.fffffffffffffp1023, 40000);
  LANES(64, 4, mathri_xlogy_p0, ref_xlogy, 0, -100, 100, 0x1p-1074, 0x1.fffffffffffffp1023, 40000);
  LANES(64, 4, mathri_xlogy_p2, ref_xlogy, 2, -100, 100, 0x1p-1074, 0x1.fffffffffffffp1023, 40000);
  LANES(64, 8, mathri_xlogy_p0, ref_xlogy, 0, -100, 100, 0x1p-1074, 0x1.fffffffffffffp1023, 40000);
  LANES(64, 8, mathri_xlogy_p2, ref_xlogy, 2, -100, 100, 0x1p-1074, 0x1.fffffffffffffp1023, 40000);
  {
  /* the special inputs */
  static const float inf = INFINITY, pos[] = {0x1p-149f, 1.0f, 0x1.fffffep127f, INFINITY},
    y0[] = {0.0f, 1.0f, 0.5f, 2.0f, -0x1p-149f, -0.0f, INFINITY, -INFINITY};
  for (size_t i = 0; i < sizeof y0 / sizeof *y0; i++) {
    EXT_BITS(mathri_xlogyf_p0(0.0f, y0[i]), 0.0);
    EXT_BITS(mathri_xlogyf_p0(-0.0f, y0[i]), 0.0);
    EXT_BITS(mathri_xlogyf_p0(NAN, y0[i]), NAN);
  }
  EXT_BITS(mathri_xlogyf_p0(0.0f, NAN), NAN);
  EXT_BITS(mathri_xlogyf_p0(NAN, NAN), NAN);
  for (size_t i = 0; i < sizeof pos / sizeof *pos; i++) {
    float x = pos[i];
    EXT_BITS(mathri_xlogyf_p0(x, inf), inf);
    EXT_BITS(mathri_xlogyf_p0(-x, inf), -inf);
    EXT_BITS(mathri_xlogyf_p0(x, 0.0f), -inf);
    EXT_BITS(mathri_xlogyf_p0(-x, 0.0f), inf);
    EXT_BITS(mathri_xlogyf_p0(x, -0x1p-149f), NAN);
    EXT_BITS(mathri_xlogyf_p0(-x, -inf), NAN);
    EXT_BITS(mathri_xlogyf_p0(x, NAN), NAN);
  }
  EXT_BITS(mathri_xlogyf_p0(inf, 1.0f), NAN);
  EXT_BITS(mathri_xlogyf_p0(-inf, 1.0f), NAN);
  EXT_BITS(mathri_xlogyf_p0(inf, 0.5f), -inf);
  EXT_BITS(mathri_xlogyf_p0(-inf, 0.5f), inf);
  EXT_BITS(mathri_xlogyf_p0(inf, 2.0f), inf);
  EXT_BITS(mathri_xlogyf_p0(-inf, 2.0f), -inf);
  }
  {
  static const double inf = INFINITY, pos[] = {0x1p-1074, 1.0, 0x1.fffffffffffffp1023, INFINITY},
    y0[] = {0.0, 1.0, 0.5, 2.0, -0x1p-1074, -0.0, INFINITY, -INFINITY};
  for (size_t i = 0; i < sizeof y0 / sizeof *y0; i++) {
    EXT_BITS(mathri_xlogy_p0(0.0, y0[i]), 0.0);
    EXT_BITS(mathri_xlogy_p2(0.0, y0[i]), 0.0);
    EXT_BITS(mathri_xlogy_p0(-0.0, y0[i]), 0.0);
    EXT_BITS(mathri_xlogy_p2(-0.0, y0[i]), 0.0);
    EXT_BITS(mathri_xlogy_p0(NAN, y0[i]), NAN);
    EXT_BITS(mathri_xlogy_p2(NAN, y0[i]), NAN);
  }
  EXT_BITS(mathri_xlogy_p0(0.0, NAN), NAN);
  EXT_BITS(mathri_xlogy_p2(0.0, NAN), NAN);
  EXT_BITS(mathri_xlogy_p0(NAN, NAN), NAN);
  EXT_BITS(mathri_xlogy_p2(NAN, NAN), NAN);
  for (size_t i = 0; i < sizeof pos / sizeof *pos; i++) {
    double x = pos[i];
    EXT_BITS(mathri_xlogy_p0(x, inf), inf);
    EXT_BITS(mathri_xlogy_p2(x, inf), inf);
    EXT_BITS(mathri_xlogy_p0(-x, inf), -inf);
    EXT_BITS(mathri_xlogy_p2(-x, inf), -inf);
    EXT_BITS(mathri_xlogy_p0(x, 0.0), -inf);
    EXT_BITS(mathri_xlogy_p2(x, 0.0), -inf);
    EXT_BITS(mathri_xlogy_p0(-x, 0.0), inf);
    EXT_BITS(mathri_xlogy_p2(-x, 0.0), inf);
    EXT_BITS(mathri_xlogy_p0(x, -0x1p-1074), NAN);
    EXT_BITS(mathri_xlogy_p2(x, -0x1p-1074), NAN);
    EXT_BITS(mathri_xlogy_p0(-x, -inf), NAN);
    EXT_BITS(mathri_xlogy_p2(-x, -inf), NAN);
    EXT_BITS(mathri_xlogy_p0(x, NAN), NAN);
    EXT_BITS(mathri_xlogy_p2(x, NAN), NAN);
  }
  EXT_BITS(mathri_xlogy_p0(inf, 1.0), NAN);
  EXT_BITS(mathri_xlogy_p2(inf, 1.0), NAN);
  EXT_BITS(mathri_xlogy_p0(-inf, 1.0), NAN);
  EXT_BITS(mathri_xlogy_p2(-inf, 1.0), NAN);
  EXT_BITS(mathri_xlogy_p0(inf, 0.5), -inf);
  EXT_BITS(mathri_xlogy_p2(inf, 0.5), -inf);
  EXT_BITS(mathri_xlogy_p0(-inf, 0.5), inf);
  EXT_BITS(mathri_xlogy_p2(-inf, 0.5), inf);
  EXT_BITS(mathri_xlogy_p0(inf, 2.0), inf);
  EXT_BITS(mathri_xlogy_p2(inf, 2.0), inf);
  EXT_BITS(mathri_xlogy_p0(-inf, 2.0), -inf);
  EXT_BITS(mathri_xlogy_p2(-inf, 2.0), -inf);
  }
  return ext_done();
}
