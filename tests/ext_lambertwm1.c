/* lambertwm1f against MPFR (tests/ext_lambertw.h, tests/ext.h). */
#include "ext_lambertw.h"

int main(void) {
  /* the words around the ends of the program's parts */
  static const uint32_t ends[] = {0xbe400000, 0xbea4cf5c, 0xbebc5ab1, 0x80000001, 0x80800000, 0xbe000000};
  for (size_t i = 0; i < sizeof ends / sizeof *ends; i++)
    for (int k = -40; k <= 40; k++) {
      float h = ext_f32(ends[i] + (uint32_t)k);
      if (h == h && !isinf(h)) EXT1(32, mathri_lambertwm1f_p0, ref_lambertwm1, 0, h, h, 1);
    }
  EXT1V(32, mathri_lambertwm1f_p0, ref_lambertwm1, 0, -0.36787942, -1.5e-45, 40000);
  EXT1(32, mathri_lambertwm1f_p0, ref_lambertwm1, 0, -0.36787942, -0.3678, 10000);
  EXT1(32, mathri_lambertwm1f_p0, ref_lambertwm1, 0, -0.36787942, -0.1875, 30000);
  EXT1(32, mathri_lambertwm1f_p0, ref_lambertwm1, 0, -0.1875, -1e-6, 30000);
  EXT_BITS(mathri_lambertwm1f_p0(-0.0f), -INFINITY);
  EXT_BITS(mathri_lambertwm1f_p0(0.0f), NAN);
  EXT_BITS(mathri_lambertwm1f_p0(1.0f), NAN);
  EXT_BITS(mathri_lambertwm1f_p0(INFINITY), NAN);
  EXT_BITS(mathri_lambertwm1f_p0(ext_f32(0xbebc5ab2)), NAN);
  EXT_BITS(mathri_lambertwm1f_p0(-1.0f), NAN);
  EXT_BITS(mathri_lambertwm1f_p0(-INFINITY), NAN);
  EXT_BITS(mathri_lambertwm1f_p0(NAN), NAN);
  return ext_done();
}
