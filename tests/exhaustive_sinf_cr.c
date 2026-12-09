/* Exhaustive check of a correctly rounded binary32 sin: every one of the 2^32 words against MPFR's
 * sin rounded to binary32 (nearest-even, with binary32's subnormals), bit for bit.  NaN and
 * infinities must give NaN, and ±0 must come back as they are.  Build: see tools/check_c.py.
 * With -DMATHRI_TEST_COS the same for cos, where ±0 give 1 as any finite word; with
 * -DMATHRI_TEST_TAN, for tan; with -DMATHRI_TEST_EXP2, for exp2, where +inf gives +inf and -inf
 * gives +0 (the finite words, overflow included, are checked like any other); with -DMATHRI_TEST_EXP,
 * likewise for exp; with -DMATHRI_TEST_LOG2, for log2, where ±0 give -inf, x < 0 and -inf give NaN
 * and +inf gives +inf; with -DMATHRI_TEST_LOG, likewise for log; with -DMATHRI_TEST_ATAN, for atan,
 * where ±inf give ±RN(π/2); with -DMATHRI_TEST_ASIN, for asin, where every input but the finite ones of
 * [-1, 1] gives NaN; with -DMATHRI_TEST_ACOS, likewise for acos, with no clause on ±0; with
 * -DMATHRI_TEST_SINH, -DMATHRI_TEST_COSH and -DMATHRI_TEST_TANH, for sinh, cosh and tanh, where
 * NaN gives NaN, every |x| >= 0x1.65a9fap6 (sinh, cosh) gives ±inf and +inf, and ±inf give ±1
 * (tanh); with -DMATHRI_TEST_ASINH, for asinh, where ±inf give ±inf; with -DMATHRI_TEST_ACOSH, for
 * acosh, where every input below 1 (-inf included) gives NaN and +inf gives +inf, with no clause on
 * ±0; with -DMATHRI_TEST_ATANH, for atanh, where every input outside [-1, 1] gives NaN and ±1 give
 * ±inf.  With -DLANES=L, the same of the SPMD FN_xL (tests/lanes32.h).
 *
 * MPFR is slow: it is called only when libm's double function does not settle the rounding.  libm is
 * within 2^-48 relative of the true value (a few ulp of binary64), far inside the margin of 2^-20
 * ulp of binary32 taken around it: when the whole margin rounds to one binary32 word, that word is
 * the correctly rounded value.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"

#ifndef FN
#error "build with -DFN=<function name>"
#endif

#if defined MATHRI_TEST_COS
#define MPFR_REF mpfr_cos
#define REF_D cos
#define ZERO_KEPT 0
#elif defined MATHRI_TEST_TAN
#define MPFR_REF mpfr_tan
#define REF_D tan
#define ZERO_KEPT 1
#elif defined MATHRI_TEST_EXP2
#define MPFR_REF mpfr_exp2
#define REF_D exp2
#define ZERO_KEPT 0
#define EXP_SPECIALS 1
#elif defined MATHRI_TEST_EXP
#define MPFR_REF mpfr_exp
#define REF_D exp
#define ZERO_KEPT 0
#define EXP_SPECIALS 1
#elif defined MATHRI_TEST_LOG2
#define MPFR_REF mpfr_log2
#define REF_D log2
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_LOG
#define MPFR_REF mpfr_log
#define REF_D log
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_ATAN
#define MPFR_REF mpfr_atan
#define REF_D atan
#define ZERO_KEPT 1
#define ATAN_SPECIALS 1
#elif defined MATHRI_TEST_ASIN
#define MPFR_REF mpfr_asin
#define REF_D asin
#define ZERO_KEPT 1
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_ACOS
#define MPFR_REF mpfr_acos
#define REF_D acos
#define ZERO_KEPT 0
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_SINH
#define MPFR_REF mpfr_sinh
#define REF_D sinh
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0xff800000u
#define HYP_OVF 0x1.65a9fap6f
#elif defined MATHRI_TEST_COSH
#define MPFR_REF mpfr_cosh
#define REF_D cosh
#define ZERO_KEPT 0
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0x7f800000u
#define HYP_OVF 0x1.65a9fap6f
#elif defined MATHRI_TEST_TANH
#define MPFR_REF mpfr_tanh
#define REF_D tanh
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x3f800000u
#define HYP_NEG 0xbf800000u
#elif defined MATHRI_TEST_ASINH
#define MPFR_REF mpfr_asinh
#define REF_D asinh
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0xff800000u
#elif defined MATHRI_TEST_ACOSH
#define MPFR_REF mpfr_acosh
#define REF_D acosh
#define ZERO_KEPT 0
#define ACOSH_SPECIALS 1
#elif defined MATHRI_TEST_ATANH
#define MPFR_REF mpfr_atanh
#define REF_D atanh
#define ZERO_KEPT 1
#define ATANH_SPECIALS 1
#else
#define MPFR_REF mpfr_sin
#define REF_D sin
#define ZERO_KEPT 1
#endif

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static double ulp32(double v) {
  double a = fabs(v);
  if (a < 0x1p-126) return 0x1p-149;
  int e;
  frexp(a, &e);
  return ldexp(1.0, e - 1 - 23);
}

/* The binary32 value every value within 2^-20 ulp of r rounds to, if there is one: then r rounds
 * to it too, with the sign of r for a zero.  An infinite r (libm's overflow) is far past binary32's. */
static int settled(double r, float *out) {
  if (isinf(r)) { *out = (float)r; return 1; }
  double m = 0x1p-20 * ulp32(r);
  if ((float)(r - m) != (float)(r + m)) return 0;
  *out = (float)r;
  return 1;
}

#define NV ((uint64_t)1 << 32)
static uint32_t word_of(uint64_t v) { return (uint32_t)v; }
#include "lanes32.h"

typedef struct { uint64_t lo, hi, n, wrong, special, mpfr; uint32_t first_wrong; } job;

static void *run(void *arg) {
  job *j = arg;
  /* binary32's exponent range: the result of mpfr_subnormalize is then exactly RN to binary32 */
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  mpfr_t x, y;
  mpfr_init2(x, 24);
  mpfr_init2(y, 24);
  evalbuf b = {0};
  for (uint64_t k = j->lo; k < j->hi; k++) {
    uint32_t w = word_of(v_at(k));
    float xf = f_of(w);
    float yf = eval_at(&b, k);
    j->n++;
#ifdef EXP_SPECIALS
    if (!isfinite(xf)) {
      uint32_t want = isnan(xf) ? 0 : (xf > 0 ? 0x7f800000u : 0);
      if (isnan(xf) ? !isnan(yf) : u_of(yf) != want) j->special++;
      continue;
    }
#elif defined LOG_SPECIALS
    if (isnan(xf) || xf < 0) { if (!isnan(yf)) j->special++; continue; }
    if (xf == 0) { if (u_of(yf) != 0xff800000u) j->special++; continue; }
    if (isinf(xf)) { if (u_of(yf) != 0x7f800000u) j->special++; continue; }
#elif defined ATAN_SPECIALS
    if (isnan(xf)) { if (!isnan(yf)) j->special++; continue; }
    if (isinf(xf)) { if (u_of(yf) != (xf > 0 ? 0x3fc90fdbu : 0xbfc90fdbu)) j->special++; continue; }
#elif defined ARC_SPECIALS
    if (!(fabsf(xf) <= 1)) { if (!isnan(yf)) j->special++; continue; }
#elif defined HYP_SPECIALS
    if (isnan(xf)) { if (!isnan(yf)) j->special++; continue; }
#ifdef HYP_OVF
    if (fabsf(xf) >= HYP_OVF) { if (u_of(yf) != (xf > 0 ? HYP_POS : HYP_NEG)) j->special++; continue; }
#else
    if (isinf(xf)) { if (u_of(yf) != (xf > 0 ? HYP_POS : HYP_NEG)) j->special++; continue; }
#endif
#elif defined ACOSH_SPECIALS
    if (!(xf >= 1)) { if (!isnan(yf)) j->special++; continue; }
    if (isinf(xf)) { if (u_of(yf) != 0x7f800000u) j->special++; continue; }
#elif defined ATANH_SPECIALS
    if (!(fabsf(xf) <= 1)) { if (!isnan(yf)) j->special++; continue; }
    if (fabsf(xf) == 1) { if (u_of(yf) != (xf > 0 ? 0x7f800000u : 0xff800000u)) j->special++; continue; }
#else
    if (!isfinite(xf)) { if (!isnan(yf)) j->special++; continue; }
#endif
    if (ZERO_KEPT && xf == 0) { if (u_of(yf) != w) j->special++; continue; }
    float want;
    if (!settled(REF_D((double)xf), &want)) {
      j->mpfr++;
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      int inex = MPFR_REF(y, x, MPFR_RNDN);
      mpfr_subnormalize(y, inex, MPFR_RNDN);
      want = mpfr_get_flt(y, MPFR_RNDN); /* exact */
    }
    if (u_of(yf) != u_of(want)) {
      if (j->wrong == 0) j->first_wrong = w;
      j->wrong++;
    }
  }
  mpfr_clears(x, y, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 8;
  int C = 64 * T; /* chunks, interleaved over the threads for balance */
  job *jobs = calloc(C, sizeof *jobs);
  pthread_t *th = calloc(T, sizeof *th);
  uint64_t total = (uint64_t)1 << 32;
  for (int c = 0; c < C; c++) {
    jobs[c].lo = total * c / C;
    jobs[c].hi = total * (c + 1) / C;
  }
  for (int base = 0; base < C; base += T) {
    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, run, &jobs[base + i]);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
  }
  uint64_t n = 0, wrong = 0, sp = 0, mp = 0;
  uint32_t fw = 0;
  for (int c = 0; c < C; c++) {
    n += jobs[c].n; sp += jobs[c].special; mp += jobs[c].mpfr;
    if (jobs[c].wrong && !wrong) fw = jobs[c].first_wrong;
    wrong += jobs[c].wrong;
  }
  printf("%llu inputs, %llu wrong specials, %llu not correctly rounded", (unsigned long long)n,
         (unsigned long long)sp, (unsigned long long)wrong);
  if (wrong) printf(" (first at 0x%08x)", fw);
  printf("; %llu through MPFR\n", (unsigned long long)mp);
  return (sp == 0 && wrong == 0) ? 0 : 1;
}
