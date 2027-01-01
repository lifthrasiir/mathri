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

#define HARD(f, ref, words) do { \
    for (unsigned i = 0; i < sizeof words / sizeof *words; i++) { \
      float a = ext_f32(words[i] - 1), b = ext_f32(words[i] + 1); \
      EXT1(32, mathri_##f##_cr, ref, EXT_CR, a, b, 8); \
      EXT1(32, mathri_##f##_cr, ref, EXT_CR, -b, -a, 8); \
      EXT1IN(32, mathri_##f##_in, ref, a, b, 8); \
      EXT1IN(32, mathri_##f##_in, ref, -b, -a, 8); \
    } \
  } while (0)

#define FAMILY(f, ref, T) do { \
    EXT1V(32, mathri_##f##_cr, ref, EXT_CR, -92.0, 92.0, 200000); \
    EXT1V(32, mathri_##f##_cr, ref, EXT_CR, -0x1.fffffep127, 0x1.fffffep127, 40000); \
    EXT1IN(32, mathri_##f##_in, ref, -92.0, 92.0, 100000); \
    EXT1IN(32, mathri_##f##_in, ref, -0x1p-140, 0x1p-140, 2000); \
    EXT1IN(32, mathri_##f##_in, ref, -0x1.fffffep127, 0x1.fffffep127, 20000); \
    EXT1V(32, mathri_##f##_p0, ref, 0, -92.0, 92.0, 200000); \
    EXT1V(32, mathri_##f##_p0, ref, 0, -1.0, 1.0, 100000); \
    EXT1V(32, mathri_##f##_p0, ref, 0, -0x1.fffffep127, 0x1.fffffep127, 40000); \
    EXT1V(32, mathri_##f##_p0, ref, 0, -0x1p-140, 0x1p-140, 2000); \
    EXT1(32, mathri_##f##_p1, ref, 1, -92.0, 92.0, 20000); \
    /* the ends of the rows and of the finite results */ \
    static const uint32_t ends[] = {0x39000000u, 0x39800000u, 0x40000000u, 0x41000000u, 0x41800000u, 0x42000000u, 0x42800000u, T}; \
    for (unsigned i = 0; i < sizeof ends / sizeof *ends; i++) { \
      float a = ext_f32(ends[i] - 300), b = ext_f32(ends[i] + 300); \
      EXT1(32, mathri_##f##_p0, ref, 0, a, b, 1000); \
      EXT1(32, mathri_##f##_p0, ref, 0, -b, -a, 1000); \
      EXT1(32, mathri_##f##_cr, ref, EXT_CR, a, b, 1000); \
      EXT1(32, mathri_##f##_cr, ref, EXT_CR, -b, -a, 1000); \
      EXT1IN(32, mathri_##f##_in, ref, a, b, 1000); \
    } \
  } while (0)

/* the inputs i0f lists as hard (Mathri/Special/BesselI/F32/CR/TMD.lean) */
static const uint32_t hard_i0[] = {
  0x39ffffffu, 0x3a000000u, 0x3a3504f3u, 0x3a5db3d7u, 0x3addb3d6u, 0x3afffffeu, 0x3b2953fbu, 0x3b2f456cu,
  0x3b5908d4u, 0x3b68f6a3u, 0x3b6f774au, 0x3b7ffff8u, 0x3bce2534u, 0x3bea0f38u, 0x3bed5166u, 0x3bffffe0u,
  0x3c1793f5u, 0x3c3fffcau, 0x3c8c7482u, 0x3c9aeae8u, 0x3cc5dd73u, 0x3d34222du, 0x3d3d7df0u, 0x3d547675u,
  0x3e833c01u, 0x3ef172b0u, 0x3f2b69bbu, 0x3f3ba169u, 0x3f5f5bddu, 0x3f5fa1fdu, 0x3f726fc7u, 0x3f89672bu,
  0x3f91f2f7u, 0x3fa08672u, 0x3fcc932cu, 0x40519be3u, 0x40747377u, 0x4077e937u, 0x40dc19a4u, 0x40ddaca2u,
  0x4102b5ddu, 0x41281a87u, 0x412f81d4u, 0x4132a754u, 0x4144e1f9u, 0x41581289u, 0x415914c6u, 0x416129c7u,
  0x41644391u, 0x416a6d06u, 0x4174e2c0u, 0x417f5f51u, 0x4181b315u, 0x418c5272u, 0x41a16f50u, 0x41abbf4du,
  0x41afaba3u, 0x41ba8ce4u, 0x41cef6c8u, 0x41d4154du, 0x41f01fc5u, 0x42069115u, 0x42120fb9u, 0x421a6790u,
  0x421c5ae6u, 0x421d941cu, 0x422bedcau, 0x423270c6u, 0x423f9debu, 0x4246b7f8u, 0x4255e5bau, 0x4269a01au,
  0x42767d62u, 0x427c91beu, 0x4289f34cu, 0x428db6e6u, 0x4290c116u, 0x42989d6eu, 0x42ae9b86u, 0x42b2adecu};
/* the inputs i1f lists as hard (Mathri/Special/BesselI/F32/CR/TMD.lean) */
static const uint32_t hard_i1[] = {
  0x39ffffffu, 0x3a214518u, 0x3a4b2ff5u, 0x3a689768u, 0x3a800000u, 0x3a9285ffu, 0x3ab89ba2u, 0x3af4daedu,
  0x3b0e55b0u, 0x3b6d56e7u, 0x3bbffffau, 0x3c024abcu, 0x3c1bd6d7u, 0x3c337ff8u, 0x3c3d9972u, 0x3c3fffe8u,
  0x3c6eb03eu, 0x3c8ddc5eu, 0x3c94978fu, 0x3cec6340u, 0x3d1b0f38u, 0x3d5f8c36u, 0x3da3d91du, 0x3dc4790du,
  0x3dc65922u, 0x3df67832u, 0x3e1b8366u, 0x3e1e6dc5u, 0x3e327138u, 0x3e5f1470u, 0x3e6c9756u, 0x3e9bcd58u,
  0x3ea70d92u, 0x3eee5bffu, 0x3efb554bu, 0x3efe9551u, 0x3f197131u, 0x3f1c8c4au, 0x3fdd5474u, 0x400a9aa5u,
  0x4026ae1bu, 0x4090477eu, 0x40a01e3du, 0x40b5c789u, 0x40c88188u, 0x4103f14bu, 0x4106986eu, 0x410db658u,
  0x4112d571u, 0x411818d4u, 0x4122d7fau, 0x412a4918u, 0x4131026eu, 0x4135406eu, 0x413bef16u, 0x41519d0du,
  0x41527a6du, 0x4154512fu, 0x41772396u, 0x4190ebd9u, 0x419c9fd8u, 0x41a1509cu, 0x41a2e9f5u, 0x41ba657eu,
  0x41ca56afu, 0x41f6aa95u, 0x41f7c819u, 0x41ffd9c7u, 0x4200fd20u, 0x4211b048u, 0x42264176u, 0x423541eau,
  0x424ac198u, 0x425854e2u, 0x425b15a7u, 0x4264509bu, 0x427a4d9du, 0x42825a20u, 0x429a4d99u, 0x42b1a642u,
  0x42b58167u};

int main(void) {
  FAMILY(i0f, ref_i0, 0x42b7cd32u);
  FAMILY(i1f, ref_i1, 0x42b7d002u);
  HARD(i0f, ref_i0, hard_i0);
  HARD(i1f, ref_i1, hard_i1);
  EXT_BITS(mathri_i0f_cr(0.0f), 1.0);
  EXT_BITS(mathri_i0f_cr(-INFINITY), INFINITY);
  EXT_BITS(mathri_i0f_cr(NAN), NAN);
  EXT_BITS(mathri_i0f_p0(0.0f), 1.0);
  EXT_BITS(mathri_i0f_p0(-0.0f), 1.0);
  EXT_BITS(mathri_i0f_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_i0f_p0(-INFINITY), INFINITY);
  EXT_BITS(mathri_i0f_p0(NAN), NAN);
  EXT_BITS(mathri_i0f_p0(ext_f32(0x42b7cd32u)), INFINITY);
  EXT_BITS(mathri_i0f_p0(-ext_f32(0x42b7cd32u)), INFINITY);
  EXT_BITS(mathri_i1f_cr(-0.0f), -0.0);
  EXT_BITS(mathri_i1f_cr(-INFINITY), -INFINITY);
  EXT_BITS(mathri_i1f_cr(NAN), NAN);
  EXT_BITS(mathri_i1f_p0(0.0f), 0.0);
  EXT_BITS(mathri_i1f_p0(-0.0f), -0.0);
  EXT_BITS(mathri_i1f_p0(INFINITY), INFINITY);
  EXT_BITS(mathri_i1f_p0(-INFINITY), -INFINITY);
  EXT_BITS(mathri_i1f_p0(NAN), NAN);
  EXT_BITS(mathri_i1f_p0(ext_f32(0x42b7d002u)), INFINITY);
  EXT_BITS(mathri_i1f_p0(-ext_f32(0x42b7d002u)), -INFINITY);
  return ext_done();
}
