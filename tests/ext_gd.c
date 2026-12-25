/* gd: atan(sinh x), the Gudermannian function, against MPFR (tests/ext.h, tools/check_ext.py). */
#include "ext.h"

/* From |x| = 1024 on the result is pi/2 far below the last bit of binary32, and MPFR's sinh would overflow. */
static void ref_gd(mpfr_t y, const mpfr_t x) {
  mpfr_t t;
  mpfr_init2(t, mpfr_get_prec(y));
  mpfr_set_si(t, mpfr_sgn(x) < 0 ? -1024 : 1024, MPFR_RNDN);
  if (mpfr_cmpabs(x, t) < 0) mpfr_set(t, x, MPFR_RNDN);
  mpfr_sinh(t, t, MPFR_RNDN);
  mpfr_atan(y, t, MPFR_RNDN);
  mpfr_clear(t);
}

#define N 60000

int main(void) {
  EXT1V(32, mathri_gdf_p0, ref_gd, 0, -0x1.fffffep127, 0x1.fffffep127, N);
  EXT1V(32, mathri_gdf_p0, ref_gd, 0, -35, 35, N);
  EXT1V(32, mathri_gdf_p0, ref_gd, 0, -1, 1, N);
  EXT1V(32, mathri_gdf_p0, ref_gd, 0, -0x1.1p-12, 0x1.1p-12, N);
  EXT1V(32, mathri_gdf_p0, ref_gd, 0, 0.8, 1.0, N);
  EXT1V(32, mathri_gdf_p0, ref_gd, 0, 31, 33, N);
  EXT1V(32, mathri_gdf_p0, ref_gd, 0, -0x1p-126, 0x1p-126, N);
  EXT1(32, mathri_gdf_p7, ref_gd, 7, -35, 35, N);
  EXT_BITS(mathri_gdf_p0(0.0f), 0.0f);
  EXT_BITS(mathri_gdf_p0(-0.0f), -0.0f);
  EXT_BITS(mathri_gdf_p0(INFINITY), 0x1.921fb6p0f);
  EXT_BITS(mathri_gdf_p0(-INFINITY), -0x1.921fb6p0f);
  EXT_BITS(mathri_gdf_p0(NAN), NAN);
  return ext_done();
}
