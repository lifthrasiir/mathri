/* i0ef, i1ef (e^-|x| I_n(x)) and i2f, and the binary64 i0, i1, i2, i0e and i1e, against MPFR, from the definitions
 * (tests/ext_bessel.h): the series of I_n for |x| <= 60, the asymptotic series above. */
#include "ext_bessel.h"

static void ref_i0e(mpfr_t y, const mpfr_t x) { ref_i(y, x, 0, 1); }
static void ref_i1e(mpfr_t y, const mpfr_t x) { ref_i(y, x, 1, 1); }
static void ref_i0(mpfr_t y, const mpfr_t x) { ref_i(y, x, 0, 0); }
static void ref_i1(mpfr_t y, const mpfr_t x) { ref_i(y, x, 1, 0); }
static void ref_i2(mpfr_t y, const mpfr_t x) { ref_i(y, x, 2, 0); }

#define MAX32 0x1.fffffep127
static void ref_same(void) { ref_check("I", ref_i_at, 60, 400); }
static void i0ef_0(void) { EXT1S(32, mathri_i0ef_p0, ref_i0e, -MAX32, MAX32, 60000); }
static void i0ef_1(void) { EXT1S(32, mathri_i0ef_p0, ref_i0e, -40, 40, 60000); }
static void i0ef_2(void) {
  EXT1S(32, mathri_i0ef_p0, ref_i0e, 30.5, 31.5, 10000);
  EXT_BITS(mathri_i0ef_p0(0.0f), 1.0);
  EXT_BITS(mathri_i0ef_p0(-0.0f), 1.0);
  EXT_BITS(mathri_i0ef_p0(INFINITY), 0.0);
  EXT_BITS(mathri_i0ef_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_i0ef_p0(NAN), NAN);
}
static void i1ef_0(void) { EXT1S(32, mathri_i1ef_p0, ref_i1e, -MAX32, MAX32, 60000); }
static void i1ef_1(void) { EXT1S(32, mathri_i1ef_p0, ref_i1e, -40, 40, 60000); }
static void i1ef_2(void) {
  EXT1S(32, mathri_i1ef_p0, ref_i1e, 30.5, 31.5, 10000);
  EXT1S(32, mathri_i1ef_p0, ref_i1e, -0x1p-125, 0x1p-125, 10000);
  EXT_BITS(mathri_i1ef_p0(0.0f), 0.0);
  EXT_BITS(mathri_i1ef_p0(-0.0f), -0.0);
  EXT_BITS(mathri_i1ef_p0(INFINITY), 0.0);
  EXT_BITS(mathri_i1ef_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_i1ef_p0(NAN), NAN);
}
static void i2f_0(void) { EXT1S(32, mathri_i2f_p0, ref_i2, -100, 100, 60000); }
static void i2f_1(void) { EXT1S(32, mathri_i2f_p0, ref_i2, -8, 8, 60000); }
static void i2f_2(void) {
  EXT1S(32, mathri_i2f_p0, ref_i2, 30.5, 31.5, 10000);
  EXT1S(32, mathri_i2f_p0, ref_i2, 91, 97, 20000); /* the overflow */
  EXT1S(32, mathri_i2f_p0, ref_i2, 0x1p-75, 0x1p-60, 20000); /* the underflow */
  EXT_BITS(mathri_i2f_p0(0.0f), 0.0);
  EXT_BITS(mathri_i2f_p0(-0.0f), 0.0);
  EXT_BITS(mathri_i2f_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_i2f_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_i2f_p0((float)MAX32), INFINITY);
  EXT_BITS(mathri_i2f_p0(NAN), NAN);
}

/* binary64: everywhere, the usual arguments, and the borders of the programs with the ends of the range. */
#define MAX64 0x1.fffffffffffffp1023
static void i0_0(void) { EXT1S(64, mathri_i0_p0, ref_i0, -720, 720, 60000); }
static void i0_1(void) { EXT1S(64, mathri_i0_p0, ref_i0, -40, 40, 60000); }
static void i0_2(void) {
  EXT1S(64, mathri_i0_p0, ref_i0, 30.5, 31.5, 10000);
  EXT1S(64, mathri_i0_p0, ref_i0, 0x1p-31, 0x1p-29, 10000);
  EXT1S(64, mathri_i0_p0, ref_i0, 713, 717, 20000); /* the overflow */
  EXT1S(64, mathri_i0_p0, ref_i0, 670, 690, 10000); /* where the directed modes change programs */
  EXT_BITS(mathri_i0_p0(0.0), 1.0);
  EXT_BITS(mathri_i0_p0(-0.0), 1.0);
  EXT_BITS(mathri_i0_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_i0_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_i0_p0(MAX64), INFINITY);
  EXT_BITS(mathri_i0_p0(-MAX64), INFINITY);
  EXT_BITS(mathri_i0_p0(NAN), NAN);
}
static void i1_0(void) { EXT1S(64, mathri_i1_p0, ref_i1, -720, 720, 60000); }
static void i1_1(void) { EXT1S(64, mathri_i1_p0, ref_i1, -40, 40, 60000); }
static void i1_2(void) {
  EXT1S(64, mathri_i1_p0, ref_i1, 30.5, 31.5, 10000);
  EXT1S(64, mathri_i1_p0, ref_i1, 0x1p-31, 0x1p-29, 10000);
  EXT1S(64, mathri_i1_p0, ref_i1, 713, 717, 20000); /* the overflow */
  EXT1S(64, mathri_i1_p0, ref_i1, 670, 690, 10000); /* where the directed modes change programs */
  EXT1S(64, mathri_i1_p0, ref_i1, -0x1p-1021, 0x1p-1021, 10000);
  EXT_BITS(mathri_i1_p0(0.0), 0.0);
  EXT_BITS(mathri_i1_p0(-0.0), -0.0);
  EXT_BITS(mathri_i1_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_i1_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_i1_p0(MAX64), INFINITY);
  EXT_BITS(mathri_i1_p0(-MAX64), -INFINITY);
  EXT_BITS(mathri_i1_p0(NAN), NAN);
}
static void i2_0(void) { EXT1S(64, mathri_i2_p0, ref_i2, -720, 720, 60000); }
static void i2_1(void) { EXT1S(64, mathri_i2_p0, ref_i2, -40, 40, 60000); }
static void i2_2(void) {
  EXT1S(64, mathri_i2_p0, ref_i2, 30.5, 31.5, 10000);
  EXT1S(64, mathri_i2_p0, ref_i2, 0x1p-31, 0x1p-29, 10000);
  EXT1S(64, mathri_i2_p0, ref_i2, 713, 717, 20000); /* the overflow */
  EXT1S(64, mathri_i2_p0, ref_i2, 0x1p-545, 0x1p-505, 20000); /* the underflow */
  EXT1S(64, mathri_i2_p0, ref_i2, 0x1p-482, 0x1p-478, 10000); /* where the directed modes change programs */
  EXT1S(64, mathri_i2_p0, ref_i2, 670, 690, 10000);
  EXT_BITS(mathri_i2_p0(0.0), 0.0);
  EXT_BITS(mathri_i2_p0(-0.0), 0.0);
  EXT_BITS(mathri_i2_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_i2_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_i2_p0(MAX64), INFINITY);
  EXT_BITS(mathri_i2_p0(-MAX64), INFINITY);
  EXT_BITS(mathri_i2_p0(NAN), NAN);
}
static void i0e_0(void) { EXT1S(64, mathri_i0e_p0, ref_i0e, -MAX64, MAX64, 60000); }
static void i0e_1(void) { EXT1S(64, mathri_i0e_p0, ref_i0e, -40, 40, 60000); }
static void i0e_2(void) {
  EXT1S(64, mathri_i0e_p0, ref_i0e, 30.5, 31.5, 10000);
  EXT1S(64, mathri_i0e_p0, ref_i0e, 0x1p57, 0x1p59, 5000); /* 1/a as 0 */
  EXT1S(64, mathri_i0e_p0, ref_i0e, 0x1p499, 0x1p501, 5000); /* the scale of a */
  EXT_BITS(mathri_i0e_p0(0.0), 1.0);
  EXT_BITS(mathri_i0e_p0(-0.0), 1.0);
  EXT_BITS(mathri_i0e_p0(INFINITY), 0.0);
  EXT_BITS(mathri_i0e_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_i0e_p0(NAN), NAN);
}
static void i1e_0(void) { EXT1S(64, mathri_i1e_p0, ref_i1e, -MAX64, MAX64, 60000); }
static void i1e_1(void) { EXT1S(64, mathri_i1e_p0, ref_i1e, -40, 40, 60000); }
static void i1e_2(void) {
  EXT1S(64, mathri_i1e_p0, ref_i1e, 30.5, 31.5, 10000);
  EXT1S(64, mathri_i1e_p0, ref_i1e, 0x1p57, 0x1p59, 5000); /* 1/a as 0 */
  EXT1S(64, mathri_i1e_p0, ref_i1e, 0x1p499, 0x1p501, 5000); /* the scale of a */
  EXT1S(64, mathri_i1e_p0, ref_i1e, 0x1p-56, 0x1p-54, 10000);
  EXT1S(64, mathri_i1e_p0, ref_i1e, -0x1p-1021, 0x1p-1021, 10000);
  EXT_BITS(mathri_i1e_p0(0.0), 0.0);
  EXT_BITS(mathri_i1e_p0(-0.0), -0.0);
  EXT_BITS(mathri_i1e_p0(INFINITY), 0.0);
  EXT_BITS(mathri_i1e_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_i1e_p0(NAN), NAN);
}

int main(void) {
  EXT_PARTS(ref_same, i0ef_0, i0ef_1, i0ef_2, i1ef_0, i1ef_1, i1ef_2, i2f_0, i2f_1, i2f_2,
            i0_0, i0_1, i0_2, i1_0, i1_1, i1_2,
            i2_0, i2_1, i2_2, i0e_0, i0e_1, i0e_2,
            i1e_0, i1e_1, i1e_2);
  return ext_done();
}
