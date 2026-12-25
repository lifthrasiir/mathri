/* asind, acosd and atand (docs/asindf.md) against MPFR's inverse functions in 1/360 turns
 * (mpfr_asinu and so on), tests/ext.h. */
#include "ext.h"

static void ref_asind(mpfr_t y, const mpfr_t x) { mpfr_asinu(y, x, 360, MPFR_RNDN); }
static void ref_acosd(mpfr_t y, const mpfr_t x) { mpfr_acosu(y, x, 360, MPFR_RNDN); }
static void ref_atand(mpfr_t y, const mpfr_t x) { mpfr_atanu(y, x, 360, MPFR_RNDN); }

#define N 300000
#define MAXF 0x1.fffffep127
#define MINF 0x1p-149

int main(void) {
  EXT1V(32, mathri_asindf_p0, ref_asind, 0, -1, 1, N);
  EXT1V(32, mathri_acosdf_p0, ref_acosd, 0, -1, 1, N);
  EXT1V(32, mathri_acosdf_p0, ref_acosd, 0, 0.999, 1, N / 4);
  EXT1V(32, mathri_atandf_p0, ref_atand, 0, -MAXF, MAXF, N);
  EXT1V(32, mathri_atandf_p0, ref_atand, 0, -4, 4, N);
  EXT1(32, mathri_asindf_p0, ref_asind, 0, MINF, 200 * MINF, 400);
  EXT1(32, mathri_atandf_p0, ref_atand, 0, MINF, 200 * MINF, 400);
  /* zeros, infinities, NaN and the inputs off the domain; the rational values */
  EXT_BITS(mathri_asindf_p0(0.f), 0.0); EXT_BITS(mathri_asindf_p0(-0.f), -0.0);
  EXT_BITS(mathri_atandf_p0(0.f), 0.0); EXT_BITS(mathri_atandf_p0(-0.f), -0.0);
  EXT_BITS(mathri_atandf_p0(INFINITY), 90.0); EXT_BITS(mathri_atandf_p0(-INFINITY), -90.0);
  static const float off[] = {NAN, INFINITY, -INFINITY, 0x1.000002p0f, -0x1.000002p0f, 2, -MAXF};
  for (int i = 0; i < 7; i++) {
    volatile float x = off[i];
    EXT_BITS(mathri_asindf_p0(x), NAN);
    EXT_BITS(mathri_acosdf_p0(x), NAN);
  }
  EXT_BITS(mathri_atandf_p0(NAN), NAN);
  EXT_BITS(mathri_asindf_p0(0.5f), 30.0); EXT_BITS(mathri_asindf_p0(-1.f), -90.0);
  EXT_BITS(mathri_acosdf_p0(0.5f), 60.0); EXT_BITS(mathri_acosdf_p0(-0.5f), 120.0);
  EXT_BITS(mathri_acosdf_p0(-1.f), 180.0); EXT_BITS(mathri_acosdf_p0(0.f), 90.0);
  EXT_BITS(mathri_atandf_p0(1.f), 45.0); EXT_BITS(mathri_atandf_p0(-1.f), -45.0);
  return ext_done();
}
