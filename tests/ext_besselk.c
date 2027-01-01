/* k0f, k1f, k2f and k0ef, k1ef (e^x K_n(x)), and the binary64 k0, k1, k2, k0e and k1e, against MPFR, from the definitions (tests/ext_bessel.h): the
 * series with log x of K_n (DLMF 10.31.1) for x <= 50, the asymptotic series above. */
#include "ext_bessel.h"

static void ref_k0(mpfr_t y, const mpfr_t x) { ref_k(y, x, 0, 0); }
static void ref_k1(mpfr_t y, const mpfr_t x) { ref_k(y, x, 1, 0); }
static void ref_k2(mpfr_t y, const mpfr_t x) { ref_k(y, x, 2, 0); }
static void ref_k0e(mpfr_t y, const mpfr_t x) { ref_k(y, x, 0, 1); }
static void ref_k1e(mpfr_t y, const mpfr_t x) { ref_k(y, x, 1, 1); }

#define MAX32 0x1.fffffep127
#define COMMON32(f, ref) \
  static void f##_0(void) { \
    EXT1S(32, mathri_##f##_p0, ref, 0x1p-149, MAX32, 40000); \
    EXT1S(32, mathri_##f##_p0, ref, 0.4, 0.6, 20000); \
  } \
  static void f##_1(void) { EXT1S(32, mathri_##f##_p0, ref, 0.001, 40, 60000); } \
  static void f##_2(void) { \
    EXT1S(32, mathri_##f##_p0, ref, 31, 33, 10000); \
    EXT1S(32, mathri_##f##_p0, ref, -2, 2, 10000);            /* NaN below 0 */ \
    EXT1S(32, mathri_##f##_p0, ref, 0x1p-149, 0x1p-120, 10000); \
    EXT_BITS(mathri_##f##_p0(0.0f), INFINITY); \
    EXT_BITS(mathri_##f##_p0(-0.0f), INFINITY); \
    EXT_BITS(mathri_##f##_p0(INFINITY), 0.0); \
    EXT_BITS(mathri_##f##_p0(-INFINITY), NAN); \
    EXT_BITS(mathri_##f##_p0(-0x1p-149f), NAN); \
    EXT_BITS(mathri_##f##_p0(NAN), NAN); \
  }
COMMON32(k0f, ref_k0)
COMMON32(k1f, ref_k1)
COMMON32(k2f, ref_k2)
COMMON32(k0ef, ref_k0e)
COMMON32(k1ef, ref_k1e)
/* the underflow, and where the programs give 0 at once */
static void k0f_3(void) { EXT1S(32, mathri_k0f_p0, ref_k0, 80, 130, 20000); }
static void k1f_3(void) { EXT1S(32, mathri_k1f_p0, ref_k1, 80, 130, 20000); }
static void k2f_3(void) {
  EXT1S(32, mathri_k2f_p0, ref_k2, 80, 130, 20000);
  EXT1S(32, mathri_k2f_p0, ref_k2, 0x1p-65, 0x1p-62, 20000); /* the overflow */
}
static void ref_same(void) { ref_check("K", ref_k_at, 50, 90); }

/* binary64: everywhere, the usual arguments, and the borders of the programs with the ends of the range. */
#define MAX64 0x1.fffffffffffffp1023
#define COMMON64(f, ref) \
  static void f##_0(void) { \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-1074, MAX64, 40000); \
    EXT1S(64, mathri_##f##_p0, ref, 0.2, 0.3, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-7, 0x1p-5, 20000);   /* the first row */ \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-35, 0x1p-33, 10000); /* where the directed modes change programs */ \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-61, 0x1p-59, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-69, 0x1p-67, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-981, 0x1p-979, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-1023, 0x1p-1021, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, 590, 610, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, 0.9, 1.1, 10000); \
  } \
  static void f##_1(void) { EXT1S(64, mathri_##f##_p0, ref, 0.001, 40, 60000); } \
  static void f##_2(void) { \
    EXT1S(64, mathri_##f##_p0, ref, 31, 33, 10000); \
    EXT1S(64, mathri_##f##_p0, ref, -2, 2, 10000);              /* NaN below 0 */ \
    EXT1S(64, mathri_##f##_p0, ref, 0x1p-1074, 0x1p-1020, 10000); /* subnormal x */ \
    EXT_BITS(mathri_##f##_p0(0.0), INFINITY); \
    EXT_BITS(mathri_##f##_p0(-0.0), INFINITY); \
    EXT_BITS(mathri_##f##_p0(INFINITY), 0.0); \
    EXT_BITS(mathri_##f##_p0(-INFINITY), NAN); \
    EXT_BITS(mathri_##f##_p0(-0x1p-1074), NAN); \
    EXT_BITS(mathri_##f##_p0(-MAX64), NAN); \
    EXT_BITS(mathri_##f##_p0(NAN), NAN); \
  }
COMMON64(k0, ref_k0)
COMMON64(k1, ref_k1)
COMMON64(k2, ref_k2)
COMMON64(k0e, ref_k0e)
COMMON64(k1e, ref_k1e)
/* the underflow, and where the programs give 0 at once */
static void k0_3(void) { EXT1S(64, mathri_k0_p0, ref_k0, 700, 746, 30000); }
static void k1_3(void) { EXT1S(64, mathri_k1_p0, ref_k1, 700, 746, 30000); }
static void k2_3(void) { EXT1S(64, mathri_k2_p0, ref_k2, 700, 746, 30000); }
static void k1_4(void) { EXT1S(64, mathri_k1_p0, ref_k1, 0x1p-62, 0x1p-58, 10000); } /* 1/x alone */
static void k2_4(void) {
  EXT1S(64, mathri_k2_p0, ref_k2, 0x1p-514, 0x1p-509, 20000); /* the overflow */
  EXT1S(64, mathri_k2_p0, ref_k2, 0x1p-451, 0x1p-447, 5000);  /* the scale of x */
}
static void k0e_3(void) {
  EXT1S(64, mathri_k0e_p0, ref_k0e, 0x1p57, 0x1p59, 5000);   /* 1/x as 0 */
  EXT1S(64, mathri_k0e_p0, ref_k0e, 0x1p499, 0x1p501, 5000); /* the scale of x */
}
static void k1e_3(void) {
  EXT1S(64, mathri_k1e_p0, ref_k1e, 0x1p57, 0x1p59, 5000);
  EXT1S(64, mathri_k1e_p0, ref_k1e, 0x1p499, 0x1p501, 5000);
  EXT1S(64, mathri_k1e_p0, ref_k1e, 0x1p-62, 0x1p-58, 10000); /* 1/x + 1 alone, 1/x alone */
  EXT1S(64, mathri_k1e_p0, ref_k1e, 0x1p-31, 0x1p-27, 10000);
}

#define ALL3(f) f##_0, f##_1, f##_2
int main(void) {
  EXT_PARTS(ref_same, ALL3(k0f), ALL3(k1f), ALL3(k2f), ALL3(k0ef), ALL3(k1ef), k0f_3, k1f_3, k2f_3,
            ALL3(k0), ALL3(k1), ALL3(k2), ALL3(k0e), ALL3(k1e),
            k0_3, k1_3, k2_3, k1_4, k2_4, k0e_3, k1e_3);
  return ext_done();
}
