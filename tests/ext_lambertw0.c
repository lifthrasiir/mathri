/* lambertw0f against MPFR (tests/ext_lambertw.h, tests/ext.h). */
#include "ext_lambertw.h"

int main(void) {
  /* the words around the ends of the program's parts */
  static const uint32_t ends[] = {0x3e000000, 0xbe000000, 0xbea4cf5c, 0xbebc5ab1, 0x7f7fffff, 0x00000001,
                                  0x80000001, 0x00800000, 0x80800000, 0x402df854, 0x3f800000};
  for (size_t i = 0; i < sizeof ends / sizeof *ends; i++)
    for (int k = -40; k <= 40; k++) {
      float h = ext_f32(ends[i] + (uint32_t)k);
      if (h == h && !isinf(h)) EXT1(32, mathri_lambertw0f_p0, ref_lambertw0, 0, h, h, 1);
    }
  EXT1V(32, mathri_lambertw0f_p0, ref_lambertw0, 0, -0.36787942, 3.4e38, 40000);
  EXT1(32, mathri_lambertw0f_p0, ref_lambertw0, 0, -0.36787942, -0.3678, 10000);
  EXT1(32, mathri_lambertw0f_p0, ref_lambertw0, 0, -0.36787942, -0.125, 20000);
  EXT1(32, mathri_lambertw0f_p0, ref_lambertw0, 0, -0.125, 0.125, 20000);
  EXT1(32, mathri_lambertw0f_p0, ref_lambertw0, 0, 0.125, 100, 30000);
  EXT_BITS(mathri_lambertw0f_p0(0.0f), 0.0);
  EXT_BITS(mathri_lambertw0f_p0(-0.0f), -0.0);
  EXT_BITS(mathri_lambertw0f_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_lambertw0f_p0(ext_f32(0xbebc5ab2)), NAN);
  EXT_BITS(mathri_lambertw0f_p0(-1.0f), NAN);
  EXT_BITS(mathri_lambertw0f_p0(-INFINITY), NAN);
  EXT_BITS(mathri_lambertw0f_p0(NAN), NAN);
  return ext_done();
}
