/* sechf, cschf, cothf, sech, csch and coth (docs/sech.md) against 1/cosh, 1/sinh and 1/tanh of MPFR: tests/ext.h. */
#include "ext.h"

static void inv(mpfr_t y, int (*f)(mpfr_t, const mpfr_t, mpfr_rnd_t), const mpfr_t x) {
  f(y, x, MPFR_RNDN);
  mpfr_ui_div(y, 1, y, MPFR_RNDN);
}
static void ref_sech(mpfr_t y, const mpfr_t x) { inv(y, mpfr_cosh, x); }
static void ref_csch(mpfr_t y, const mpfr_t x) { inv(y, mpfr_sinh, x); }
/* Past |x| = 111 or so tanh x rounds to +-1 at 320 bits, where coth x is still past it in magnitude:
 * the next number, so that the directed roundings see the side. */
static void ref_coth(mpfr_t y, const mpfr_t x) {
  inv(y, mpfr_tanh, x);
  if (mpfr_number_p(x) && mpfr_cmp_ui(y, 1) == 0) mpfr_nextabove(y);
  if (mpfr_number_p(x) && mpfr_cmp_si(y, -1) == 0) mpfr_nextbelow(y);
}

/* Around the word w, both signs: the ends of the branches and the listed hard inputs. */
#define NEAR32(T, w, d) do { \
    float a = ext_f32((w) > (d) ? (w) - (d) : 1), b = ext_f32((w) + (d)); \
    T(a, b); T(-b, -a); \
  } while (0)
#define T_SECH(a, b) EXT1(32, mathri_sechf_cr, ref_sech, EXT_CR, a, b, 400); \
  EXT1IN(32, mathri_sechf_in, ref_sech, a, b, 400)
#define T_CSCH(a, b) EXT1(32, mathri_cschf_cr, ref_csch, EXT_CR, a, b, 400); \
  EXT1IN(32, mathri_cschf_in, ref_csch, a, b, 400)
#define T_COTH(a, b) EXT1(32, mathri_cothf_cr, ref_coth, EXT_CR, a, b, 400); \
  EXT1IN(32, mathri_cothf_in, ref_coth, a, b, 400)

#define FAMILY(f, ref, LO, HI) do { \
    EXT1V(32, mathri_##f##_cr, ref, EXT_CR, LO, HI, 400000); \
    /* these names run _cr: correctly rounded too, in every mode */ \
    EXT1V(32, mathri_##f##_p0, ref, EXT_CR, LO, HI, 40000); \
    EXT1V(32, mathri_##f##_p2, ref, EXT_CR, LO, HI, 20000); \
    EXT1IN(32, mathri_##f##_in, ref, LO, HI, 200000); \
  } while (0)

int main(void) {
  const float inf = INFINITY, nan_ = NAN, big = 0x1.fffffep127f;
  FAMILY(sechf, ref_sech, -110.0, 110.0);
  FAMILY(cschf, ref_csch, 0x1p-149, 110.0);
  FAMILY(cschf, ref_csch, -110.0, -0x1p-149);
  FAMILY(cothf, ref_coth, 0x1p-149, 20.0);
  FAMILY(cothf, ref_coth, -20.0, -0x1p-149);
  EXT1V(32, mathri_sechf_cr, ref_sech, EXT_CR, 100.0, 1000.0, 20000);
  EXT1V(32, mathri_cschf_cr, ref_csch, EXT_CR, 100.0, 1000.0, 20000);
  EXT1V(32, mathri_cothf_cr, ref_coth, EXT_CR, 5.0, 1000.0, 20000);

  static const uint32_t ends[] = {0x00200000u, 0x00800000u, 0x32800000u, 0x39000000u, 0x41100000u,
                                  0x42cff1b5u, 0x42d20000u, 0x442c0000u};
  for (unsigned i = 0; i < sizeof ends / sizeof *ends; i++) {
    NEAR32(T_SECH, ends[i], 200u);
    NEAR32(T_CSCH, ends[i], 200u);
    NEAR32(T_COTH, ends[i], 200u);
  }
  /* the powers of two, whose reciprocal is on the grid */
  for (uint32_t e = 1; e < 134; e++) {
    NEAR32(T_CSCH, e << 23, 1u);
    NEAR32(T_COTH, e << 23, 1u);
    NEAR32(T_SECH, e << 23, 1u);
  }
  /* the inputs sechf lists as hard (Mathri/Special/Sech/F32/CR/TMD.lean) */
  static const uint32_t hard_sech[] = {
    0x39800000u, 0x40cbffb5u, 0x4236bd8cu};
  for (unsigned i = 0; i < sizeof hard_sech / sizeof *hard_sech; i++) NEAR32(T_SECH, hard_sech[i], 1u);
  /* the inputs cschf lists as hard (Mathri/Special/Sech/F32/CR/TMD.lean) */
  static const uint32_t hard_csch[] = {
    0x32800000u, 0x33000000u, 0x33800000u, 0x3407cc45u, 0x340efa43u, 0x34109909u, 0x34186799u, 0x341beaafu,
    0x3420ddd1u, 0x34224cf7u, 0x3426449fu, 0x342b8be1u, 0x342d1367u, 0x34e071f9u, 0x3781e176u, 0x37c80427u,
    0x3b3e7fb1u, 0x3dd578ccu, 0x3f1d3d28u, 0x3ffa1888u, 0x4236bd8cu};
  for (unsigned i = 0; i < sizeof hard_csch / sizeof *hard_csch; i++) NEAR32(T_CSCH, hard_csch[i], 1u);
  /* the inputs cothf lists as hard (Mathri/Special/Sech/F32/CR/TMD.lean) */
  static const uint32_t hard_coth[] = {
    0x32800000u, 0x33000000u, 0x33c100c1u, 0x350ae8f1u, 0x36fd778au, 0x3b0d62c4u, 0x3b3dbeceu, 0x3d47c9b6u,
    0x3e7b93ceu, 0x406dcbf9u};
  for (unsigned i = 0; i < sizeof hard_coth / sizeof *hard_coth; i++) NEAR32(T_COTH, hard_coth[i], 1u);

  /* binary64: the branches, subnormal results and the pole */
#define FAMILY64(f, ref, LO, HI, n) do { EXT1V(64, mathri_##f##_p0, ref, 0, LO, HI, n); \
    EXT1V(64, mathri_##f##_p1, ref, 1, LO, HI, (n) / 8); } while (0)
#define BOTH64(f, ref, LO, HI, n) do { FAMILY64(f, ref, LO, HI, n); FAMILY64(f, ref, -(HI), -(LO), n); } while (0)
  BOTH64(sech, ref_sech, 0x1p-1074, 760.0, 200000);
  BOTH64(csch, ref_csch, 0x1p-1074, 760.0, 200000);
  BOTH64(coth, ref_coth, 0x1p-1074, 760.0, 200000);
  BOTH64(sech, ref_sech, 700.0, 746.0, 40000);
  BOTH64(csch, ref_csch, 700.0, 746.0, 40000);
  BOTH64(sech, ref_sech, 0x1p-30, 30.0, 100000);
  BOTH64(csch, ref_csch, 0x1p-30, 30.0, 100000);
  BOTH64(coth, ref_coth, 0x1p-30, 30.0, 100000);
  BOTH64(csch, ref_csch, 0x1p-1026, 0x1p-1022, 20000);
  BOTH64(coth, ref_coth, 0x1p-1026, 0x1p-1022, 20000);
  static const double ends64[] = {0x1p-1024, 0x1p-1022, 0x1p-28, 0x1p-3, 26.0, 0x1.62e2ddb8e9edp9,
                                  0x1.74910d52d3052p9, 745.0, 0x1p1023};
  for (unsigned i = 0; i < sizeof ends64 / sizeof *ends64; i++) {
    double a = ext_f64(ext_b64(ends64[i]) - 50), b = ext_f64(ext_b64(ends64[i]) + 50);
    BOTH64(sech, ref_sech, a, b, 800);
    BOTH64(csch, ref_csch, a, b, 800);
    BOTH64(coth, ref_coth, a, b, 800);
  }
#define ENDS64(f, at0, atinf) do { \
    EXT_BITS(mathri_##f##_p0(0.0), at0); EXT_BITS(mathri_##f##_p0(INFINITY), atinf); \
    EXT_BITS(mathri_##f##_p0(NAN), NAN); } while (0)
  ENDS64(sech, 1.0, 0.0);
  ENDS64(csch, INFINITY, 0.0);
  ENDS64(coth, INFINITY, 1.0);
  EXT_BITS(mathri_sech_p0(-0.0), 1.0);
  EXT_BITS(mathri_sech_p0(-INFINITY), 0.0);
  EXT_BITS(mathri_csch_p0(-0.0), -INFINITY);
  EXT_BITS(mathri_csch_p0(-INFINITY), -0.0);
  EXT_BITS(mathri_coth_p0(-0.0), -INFINITY);
  EXT_BITS(mathri_coth_p0(-INFINITY), -1.0);

  EXT_BITS(mathri_sechf_cr(0.0f), 1.0);
  EXT_BITS(mathri_sechf_cr(-0.0f), 1.0);
  EXT_BITS(mathri_sechf_cr(inf), 0.0);
  EXT_BITS(mathri_sechf_cr(-inf), 0.0);
  EXT_BITS(mathri_sechf_cr(nan_), NAN);
  EXT_BITS(mathri_cschf_cr(0.0f), INFINITY);
  EXT_BITS(mathri_cschf_cr(-0.0f), -INFINITY);
  EXT_BITS(mathri_cschf_cr(inf), 0.0);
  EXT_BITS(mathri_cschf_cr(-inf), -0.0);
  EXT_BITS(mathri_cschf_cr(nan_), NAN);
  EXT_BITS(mathri_cothf_cr(0.0f), INFINITY);
  EXT_BITS(mathri_cothf_cr(-0.0f), -INFINITY);
  EXT_BITS(mathri_cothf_cr(inf), 1.0);
  EXT_BITS(mathri_cothf_cr(-inf), -1.0);
  EXT_BITS(mathri_cothf_cr(nan_), NAN);
#define ENDS(f, x, l, h) EXT_BITS(mathri_##f##_in(x).lo, l); EXT_BITS(mathri_##f##_in(x).hi, h)
  ENDS(sechf, 0.0f, 1.0, 1.0);
  ENDS(sechf, inf, 0.0, 0.0);
  ENDS(sechf, -inf, 0.0, 0.0);
  ENDS(sechf, nan_, NAN, NAN);
  ENDS(sechf, big, 0.0, 0x1p-149);
  ENDS(cschf, 0.0f, INFINITY, INFINITY);
  ENDS(cschf, -0.0f, -INFINITY, -INFINITY);
  ENDS(cschf, inf, 0.0, 0.0);
  ENDS(cschf, -inf, -0.0, -0.0);
  ENDS(cschf, nan_, NAN, NAN);
  ENDS(cschf, big, 0.0, 0x1p-149);
  ENDS(cschf, -big, -0x1p-149, -0.0);
  ENDS(cschf, 0x1p-128f, big, INFINITY);
  ENDS(cschf, -0x1p-149f, -INFINITY, -big);
  ENDS(cothf, 0.0f, INFINITY, INFINITY);
  ENDS(cothf, -0.0f, -INFINITY, -INFINITY);
  ENDS(cothf, inf, 1.0, 1.0);
  ENDS(cothf, -inf, -1.0, -1.0);
  ENDS(cothf, nan_, NAN, NAN);
  return ext_done();
}
