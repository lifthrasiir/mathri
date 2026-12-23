/* Exhaustive check of a correctly rounded binary32 sin: every one of the 2^32 words against the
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
 * (tanh, and erf with -DMATHRI_TEST_ERF); with -DMATHRI_TEST_ERFC, for erfc, where NaN gives NaN,
 * +inf gives +0 and -inf gives 2; with -DMATHRI_TEST_ASINH, for asinh (and cbrt with
 * -DMATHRI_TEST_CBRT), where ±inf give ±inf; with -DMATHRI_TEST_ACOSH, for
 * acosh, where every input below 1 (-inf included) gives NaN and +inf gives +inf, with no clause on
 * ±0; with -DMATHRI_TEST_ATANH, for atanh, where every input outside [-1, 1] gives NaN and ±1 give
 * ±inf; with -DMATHRI_TEST_EXP10, as for exp; with -DMATHRI_TEST_EXPM1 (EXP2M1, EXP10M1), for expm1
 * (exp2m1, exp10m1), where +inf gives +inf, -inf gives -1 and ±0 come back; with -DMATHRI_TEST_LOG10, as
 * for log; with -DMATHRI_TEST_LOG1P (LOG2P1, LOG10P1), for log1p (log2p1, log10p1), where every input
 * below -1 (-inf included) gives NaN, -1 gives -inf, +inf gives +inf and ±0 come back; with
 * -DMATHRI_TEST_ATANPI, for atanpi, where ±inf give ±1/2; with -DMATHRI_TEST_ASINPI and
 * -DMATHRI_TEST_ACOSPI, as for asin and acos; with -DMATHRI_TEST_TGAMMA, for tgamma, where NaN and
 * the negative integers (-inf included) give NaN, ±0 give ±inf, +inf and every input from 36 on
 * +inf, and every one to -48 the zero of the sign of Gamma(x) (the table stops there); with -DMATHRI_TEST_LGAMMA, for lgamma, where NaN gives NaN, and ±0, the
 * negative integers and ±inf give +inf; with -DMATHRI_TEST_RSQRT, for rsqrt, where NaN and every
 * input below -0 (-inf included) give NaN, ±0 give ±inf and +inf gives +0.  With
 * -DLANES=L, the same of the SPMD FN_xL (tests/lanes32.h).
 *
 * The correctly rounded values are those of the function's table (tests/reftab.h,
 * -DREFTAB=\"sinf\" and so on, in the directory $MATHRI_REFTAB), made with MPFR.
 * MATHRI_TEST_SAMPLE=N in the environment: on a sample of the words only (tests/sample32.h).
 */
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"
#include "reftab.h"
#include "sample32.h"

#ifndef REFTAB
#error "build with -DREFTAB=<the table name, quoted>"
#endif
static reftab tab;

#ifndef FN
#error "build with -DFN=<function name>"
#endif

#if defined MATHRI_TEST_COS
#define ZERO_KEPT 0
#elif defined MATHRI_TEST_TAN
#define ZERO_KEPT 1
#elif defined MATHRI_TEST_EXP2
#define ZERO_KEPT 0
#define EXP_SPECIALS 1
#elif defined MATHRI_TEST_EXP
#define ZERO_KEPT 0
#define EXP_SPECIALS 1
#elif defined MATHRI_TEST_LOG2
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_LOG
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_ATAN
#define ZERO_KEPT 1
#define ATAN_SPECIALS 1
#elif defined MATHRI_TEST_ATANPI
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x3f000000u
#define HYP_NEG 0xbf000000u
#elif defined MATHRI_TEST_ASINPI
#define ZERO_KEPT 1
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_ACOSPI
#define ZERO_KEPT 0
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_ASIN
#define ZERO_KEPT 1
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_ACOS
#define ZERO_KEPT 0
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_SINH
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0xff800000u
#define HYP_OVF 0x1.65a9fap6f
#elif defined MATHRI_TEST_COSH
#define ZERO_KEPT 0
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0x7f800000u
#define HYP_OVF 0x1.65a9fap6f
#elif defined MATHRI_TEST_TANH || defined MATHRI_TEST_ERF
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x3f800000u
#define HYP_NEG 0xbf800000u
#elif defined MATHRI_TEST_ERFC
#define ZERO_KEPT 0
#define HYP_SPECIALS 1
#define HYP_POS 0u
#define HYP_NEG 0x40000000u
#elif defined MATHRI_TEST_ASINH || defined MATHRI_TEST_CBRT
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0xff800000u
#elif defined MATHRI_TEST_ACOSH
#define ZERO_KEPT 0
#define ACOSH_SPECIALS 1
#elif defined MATHRI_TEST_ATANH
#define ZERO_KEPT 1
#define ATANH_SPECIALS 1
#elif defined MATHRI_TEST_EXP10
#define ZERO_KEPT 0
#define EXP_SPECIALS 1
#elif defined MATHRI_TEST_EXPM1 || defined MATHRI_TEST_EXP2M1 || defined MATHRI_TEST_EXP10M1
#define ZERO_KEPT 1
#define EXP_SPECIALS 1
#define EXP_NEG 0xbf800000u
#elif defined MATHRI_TEST_LOG10
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_TGAMMA
#define ZERO_KEPT 0
#define TGAMMA_SPECIALS 1
#elif defined MATHRI_TEST_LGAMMA
#define ZERO_KEPT 0
#define LGAMMA_SPECIALS 1
#elif defined MATHRI_TEST_RSQRT
#define ZERO_KEPT 0
#define RSQRT_SPECIALS 1
#elif defined MATHRI_TEST_LOG1P || defined MATHRI_TEST_LOG2P1 || defined MATHRI_TEST_LOG10P1
#define ZERO_KEPT 1
#define LOG1P_SPECIALS 1
#else
#define ZERO_KEPT 1
#endif

#ifndef EXP_NEG
#define EXP_NEG 0u
#endif

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

#define NV ((uint64_t)1 << 32)
static uint32_t word_of(uint64_t v) { return (uint32_t)v; }
#include "lanes32.h"
/* The index of a word: the inverse of word_of(v_at(k)). */
static int64_t index_of(uint32_t w) {
  uint64_t v = w;
  return (int64_t)(v % (NV / LANES) * LANES + v / (NV / LANES));
}

typedef struct { uint64_t lo, hi, n, wrong, special, undecided; uint32_t first_wrong; } job;

static void *run(void *arg) {
  job *j = arg;
  evalbuf b = {0};
  SAMPLE32_FOR(k, j->lo, j->hi) {
    uint32_t w = word_of(v_at(k));
    float xf = f_of(w);
    float yf = eval_at(&b, k);
    j->n++;
#ifdef EXP_SPECIALS
    if (!isfinite(xf)) {
      uint32_t want = isnan(xf) ? 0 : (xf > 0 ? 0x7f800000u : EXP_NEG);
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
#elif defined LOG1P_SPECIALS
    if (!(xf >= -1)) { if (!isnan(yf)) j->special++; continue; }
    if (xf == -1) { if (u_of(yf) != 0xff800000u) j->special++; continue; }
    if (isinf(xf)) { if (u_of(yf) != 0x7f800000u) j->special++; continue; }
#elif defined TGAMMA_SPECIALS
    if (isnan(xf) || (xf < 0 && xf == floorf(xf))) { if (!isnan(yf)) j->special++; continue; }
    if (xf == 0 || isinf(xf)) {
      if (u_of(yf) != (signbit(xf) ? 0xff800000u : 0x7f800000u)) j->special++;
      continue;
    }
    /* past the table: from 36 on, +inf; to -48, |Gamma(x)| < 2^-170, 0 of the sign of Gamma(x),
     * (-1)^floor(x) */
    if (xf >= 36) { if (u_of(yf) != 0x7f800000u) j->special++; continue; }
    if (xf <= -48) {
      if (u_of(yf) != (((int64_t)floorf(xf) & 1) ? 0x80000000u : 0)) j->special++;
      continue;
    }
#elif defined LGAMMA_SPECIALS
    if (isnan(xf)) { if (!isnan(yf)) j->special++; continue; }
    if (isinf(xf) || xf == 0 || (xf < 0 && xf == floorf(xf))) {
      if (u_of(yf) != 0x7f800000u) j->special++;
      continue;
    }
#elif defined RSQRT_SPECIALS
    if (!(xf >= 0)) { if (!isnan(yf)) j->special++; continue; }
    if (xf == 0) {
      if (u_of(yf) != (signbit(xf) ? 0xff800000u : 0x7f800000u)) j->special++;
      continue;
    }
    if (isinf(xf)) { if (u_of(yf) != 0) j->special++; continue; }
#else
    if (!isfinite(xf)) { if (!isnan(yf)) j->special++; continue; }
#endif
    if (ZERO_KEPT && xf == 0) { if (u_of(yf) != w) j->special++; continue; }
    float want;
    int side;
    if (!reftab_get(&tab, xf, &want, &side)) { j->undecided++; continue; }
    if (u_of(yf) != u_of(want)) {
      if (j->wrong == 0) j->first_wrong = w;
      j->wrong++;
    }
  }
  return NULL;
}

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 8;
  reftab_load(&tab, REFTAB);
  int C = 64 * T; /* chunks, interleaved over the threads for balance */
  job *jobs = calloc(C, sizeof *jobs);
  pthread_t *th = calloc(T, sizeof *th);
  uint64_t total = (uint64_t)1 << 32;
  sample32_init(total, index_of);
  for (int c = 0; c < C; c++) {
    jobs[c].lo = total * c / C;
    jobs[c].hi = total * (c + 1) / C;
  }
  for (int base = 0; base < C; base += T) {
    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, run, &jobs[base + i]);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
  }
  uint64_t n = 0, wrong = 0, sp = 0, und = 0;
  uint32_t fw = 0;
  for (int c = 0; c < C; c++) {
    n += jobs[c].n; sp += jobs[c].special; und += jobs[c].undecided;
    if (jobs[c].wrong && !wrong) fw = jobs[c].first_wrong;
    wrong += jobs[c].wrong;
  }
  printf("%llu inputs, %llu wrong specials, %llu not correctly rounded", (unsigned long long)n,
         (unsigned long long)sp, (unsigned long long)wrong);
  if (wrong) printf(" (first at 0x%08x)", fw);
  printf("; %llu not in the table %s (MPFR %s)\n", (unsigned long long)und, REFTAB, tab.h.mpfr);
  return (sp == 0 && wrong == 0 && und == 0) ? 0 : 1;
}
