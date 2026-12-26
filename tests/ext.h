/* The harness of tests/ext_<func>.c: public functions of any family against a reference written with
 * MPFR. A test defines references
 *
 *     static void ref_f(mpfr_t y, const mpfr_t x);                  (one argument)
 *     static void ref_g(mpfr_t y, const mpfr_t a, const mpfr_t b);  (two)
 *
 * whose result is right to well beyond EXT_ERR (2^-100, relative; a reference that cancels sets its
 * own temporaries' precision). y has 400 bits for binary32 and 2400 for binary64, so that a directed
 * mode sees on which side of 1 the value e^(x^2) of a subnormal x lies: temporaries that such a
 * difference goes through take mpfr_get_prec(y). It calls, for every public name,
 *
 *     EXT1(32, mathri_gdf_cr, ref_gd, EXT_CR, lo, hi, n);   the scalar name
 *     EXT1V(32, mathri_gdf_cr, ref_gd, EXT_CR, lo, hi, n);  the same and its SPMD versions
 *     EXT1IN(32, mathri_gdf_in, ref_gd, lo, hi, n);         an interval version
 *     EXT2(64, mathri_xlogy_p0, ref_xlogy, 0, lo, hi, lo2, hi2, n);
 *
 * with the accuracy EXT_CR or the N of _pN: n random inputs of [lo, hi], half uniform and half
 * uniform in the word (every exponent alike), with the ends, in RN, RD, RU and RZ. Correct rounding
 * is compared bit for bit, an error in ulps of the exact result, an interval's ends with the
 * directed roundings. Special inputs (NaN, infinities, zeros, poles) are the test's own: EXT_BITS.
 * main ends with `return ext_done();`. tools/check_ext.py builds and runs. */
#ifndef MATHRI_TESTS_EXT_H
#define MATHRI_TESTS_EXT_H
#include <fenv.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri_special.h"

#define EXT_CR (-1)
#define EXT_ERR 100

static long ext_nbad, ext_n;
static uint64_t ext_s = 20261225;
static const int ext_modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t ext_rnd[4] = {MPFR_RNDN, MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
static const char *const ext_mname[4] = {"RN", "RD", "RU", "RZ"};

static inline uint64_t ext_next(void) { /* splitmix64 */
  uint64_t z = (ext_s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static inline uint32_t ext_b32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline uint64_t ext_b64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline float ext_f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static inline double ext_f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }

/* The words in the order of the numbers, for inputs uniform in the word. */
static inline int64_t ext_ord(int bits, double x) {
  if (bits == 32) { uint32_t u = ext_b32((float)x); return u >> 31 ? -(int64_t)(u & 0x7fffffffu) : (int64_t)u; }
  uint64_t u = ext_b64(x);
  return u >> 63 ? -(int64_t)(u & INT64_MAX) : (int64_t)u;
}
static inline double ext_unord(int bits, int64_t k) {
  double a = bits == 32 ? (double)ext_f32((uint32_t)(k < 0 ? -k : k)) : ext_f64((uint64_t)(k < 0 ? -k : k));
  return k < 0 ? -a : a;
}
static inline double ext_input(int bits, long i, double lo, double hi) {
  if (i == 0) return lo;
  if (i == 1) return hi;
  double x;
  if (i & 1) {
    x = lo + (double)(ext_next() >> 11) * 0x1p-53 * (hi - lo);
    if (bits == 32) x = (double)(float)x;
  } else {
    int64_t a = ext_ord(bits, lo), b = ext_ord(bits, hi);
    x = ext_unord(bits, a + (int64_t)(ext_next() % ((uint64_t)b - (uint64_t)a + 1)));
  }
  return x < lo ? lo : x > hi ? hi : x;
}

/* v rounded to the format in the mode, subnormals and overflow included. */
static inline double ext_round(int bits, const mpfr_t v, mpfr_rnd_t r) {
  return bits == 32 ? (double)mpfr_get_flt(v, r) : mpfr_get_d(v, r);
}

/* A result y of the mode m against the exact value v. */
static inline void ext_one(const char *name, int bits, int acc, int m, double a, double b, double y,
                           const mpfr_t v) {
  ext_n++;
  double want = ext_round(bits, v, ext_rnd[acc == EXT_CR ? m : 0]);
  int ok;
  double err = 0;
  if (mpfr_nan_p(v)) ok = isnan(y);
  else if (acc == EXT_CR || mpfr_inf_p(v)) ok = y == want;
  else if (!isfinite(y)) ok = !isfinite(want) && y == want;
  else {
    mpfr_t d;
    mpfr_init2(d, 320);
    int emin = bits == 32 ? -149 : -1074, p = bits == 32 ? 24 : 53;
    long e = mpfr_zero_p(v) ? emin : (long)mpfr_get_exp(v) - p;
    if (e < emin) e = emin;
    mpfr_sub_d(d, v, y, MPFR_RNDN);
    mpfr_div_2si(d, d, e, MPFR_RNDN);
    err = fabs(mpfr_get_d(d, MPFR_RNDA));
    ok = err <= ldexp(1, acc);
    mpfr_clear(d);
  }
  if (!ok && ext_nbad++ < 40)
    printf("BAD %s %s: (%a, %a) gives %a, want %a (error %.4g ulp)\n", name, ext_mname[m], a, b, y, want, err);
}
static inline void ext_in(const char *name, int bits, int m, double a, double b, double lo, double hi,
                          const mpfr_t v) {
  ext_n++;
  double l = ext_round(bits, v, MPFR_RNDD), h = ext_round(bits, v, MPFR_RNDU);
  if (!(mpfr_nan_p(v) ? isnan(lo) && isnan(hi) : lo == l && hi == h) && ext_nbad++ < 40)
    printf("BAD %s %s: (%a, %a) gives [%a, %a], want [%a, %a]\n", name, ext_mname[m], a, b, lo, hi, l, h);
}

#define EXT_T32 float
#define EXT_T64 double
#define EXT_VARS(bits) mpfr_t ext_x, ext_z, ext_v; mpfr_inits2(64, ext_x, ext_z, (mpfr_ptr)0); mpfr_init2(ext_v, (bits) == 32 ? 400 : 2400)
#define EXT_FREE mpfr_clears(ext_x, ext_z, ext_v, (mpfr_ptr)0)
#define EXT_MODES(call) for (int ext_m = 0; ext_m < 4; ext_m++) { fesetround(ext_modes[ext_m]); call; }

#define EXT1(bits, fn, ref, acc, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); ref(ext_v, ext_x); \
      EXT_MODES(volatile EXT_T##bits ext_y = fn(ext_a); fesetround(FE_TONEAREST); \
                ext_one(#fn, bits, acc, ext_m, ext_a, 0, ext_y, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT1IN(bits, fn, ref, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); ref(ext_v, ext_x); \
      EXT_MODES(mathri_f##bits##_in ext_y = fn(ext_a); fesetround(FE_TONEAREST); \
                ext_in(#fn, bits, ext_m, ext_a, 0, ext_y.lo, ext_y.hi, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT1L(bits, L, fn, ref, acc, ext_lo, ext_hi, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i += L) { \
      mathri_f##bits##x##L ext_a, ext_y; \
      for (int k = 0; k < L; k++) ext_a[k] = (EXT_T##bits)ext_input(bits, ext_i + k, ext_lo, ext_hi); \
      EXT_MODES(ext_y = fn##_x##L(ext_a); fesetround(FE_TONEAREST); \
        for (int k = 0; k < L; k++) { \
          mpfr_set_d(ext_x, ext_a[k], MPFR_RNDN); ref(ext_v, ext_x); \
          ext_one(#fn "_x" #L, bits, acc, ext_m, ext_a[k], 0, ext_y[k], ext_v); }) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT_LANES32(fn, ref, acc, ext_lo, ext_hi, n) \
  EXT1L(32, 4, fn, ref, acc, ext_lo, ext_hi, n); EXT1L(32, 8, fn, ref, acc, ext_lo, ext_hi, n); EXT1L(32, 16, fn, ref, acc, ext_lo, ext_hi, n)
#define EXT_LANES64(fn, ref, acc, ext_lo, ext_hi, n) \
  EXT1L(64, 2, fn, ref, acc, ext_lo, ext_hi, n); EXT1L(64, 4, fn, ref, acc, ext_lo, ext_hi, n); EXT1L(64, 8, fn, ref, acc, ext_lo, ext_hi, n)
#define EXT1V(bits, fn, ref, acc, ext_lo, ext_hi, n) do { \
    EXT1(bits, fn, ref, acc, ext_lo, ext_hi, n); EXT_LANES##bits(fn, ref, acc, ext_lo, ext_hi, (n) / 8); \
  } while (0)
#define EXT2(bits, fn, ref, acc, ext_lo, ext_hi, ext_lo2, ext_hi2, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      volatile EXT_T##bits ext_b = (EXT_T##bits)ext_input(bits, ext_i < 4 ? ext_i >> 1 : (long)(ext_next() >> 2) | 2, ext_lo2, ext_hi2); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); mpfr_set_d(ext_z, ext_b, MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
      EXT_MODES(volatile EXT_T##bits ext_y = fn(ext_a, ext_b); fesetround(FE_TONEAREST); \
                ext_one(#fn, bits, acc, ext_m, ext_a, ext_b, ext_y, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)
#define EXT2IN(bits, fn, ref, ext_lo, ext_hi, ext_lo2, ext_hi2, n) do { \
    EXT_VARS(bits); \
    for (long ext_i = 0; ext_i < (n); ext_i++) { \
      volatile EXT_T##bits ext_a = (EXT_T##bits)ext_input(bits, ext_i, ext_lo, ext_hi); \
      volatile EXT_T##bits ext_b = (EXT_T##bits)ext_input(bits, ext_i < 4 ? ext_i >> 1 : (long)(ext_next() >> 2) | 2, ext_lo2, ext_hi2); \
      mpfr_set_d(ext_x, ext_a, MPFR_RNDN); mpfr_set_d(ext_z, ext_b, MPFR_RNDN); ref(ext_v, ext_x, ext_z); \
      EXT_MODES(mathri_f##bits##_in ext_y = fn(ext_a, ext_b); fesetround(FE_TONEAREST); \
                ext_in(#fn, bits, ext_m, ext_a, ext_b, ext_y.lo, ext_y.hi, ext_v)) \
    } \
    EXT_FREE; \
  } while (0)

/* A special result: the same bits (any NaN for a NaN), in every mode. */
#define EXT_BITS(call, want) do { \
    EXT_MODES(volatile double ext_y = (double)(call); fesetround(FE_TONEAREST); double ext_w = (double)(want); ext_n++; \
      if (!(isnan(ext_w) ? isnan(ext_y) : ext_b64(ext_y) == ext_b64(ext_w)) && ext_nbad++ < 40) \
        printf("BAD %s %s: gives %a, want %a\n", #call, ext_mname[ext_m], ext_y, ext_w)) \
  } while (0)

static inline int ext_done(void) {
  printf("%ld results, %ld bad\n", ext_n, ext_nbad);
  return ext_nbad != 0;
}
#endif
