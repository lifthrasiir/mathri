/* Exhaustive check of a generated binary32 sin against the libm double sin, over every finite
 * float with |x| <= M, or over all 2^32 words when M is "full": then NaN and infinities must give
 * NaN, and ±0 must come back bit for bit.  With -DMATHRI_TEST_COS, of a cos against the double cos
 * (no clause on ±0: cos(±0) = 1 is checked like any other value); with -DMATHRI_TEST_TAN, of a tan
 * against the double tan; with -DMATHRI_TEST_EXP2, of an exp2 against the double exp2, where +inf
 * gives +inf, -inf gives +0 and every x >= 128 must give +inf; with -DMATHRI_TEST_EXP, likewise of an exp
 * against the double exp, with every x >= 0x1.62e43p6 (the least float above 128 log 2) giving +inf;
 * with -DMATHRI_TEST_LOG2, of a log2 against the double log2, where ±0 give -inf, x < 0 and -inf give
 * NaN and +inf gives +inf; with -DMATHRI_TEST_LOG, likewise of a log against the double log; with -DMATHRI_TEST_ATAN, of an atan
 * against the double atan, where ±inf give ±RN(π/2) and ±0 come back; with -DMATHRI_TEST_ASIN, of an
 * asin, where every input but the finite ones of [-1, 1] gives NaN and ±0 come back; with
 * -DMATHRI_TEST_ACOS, likewise of an acos, with no clause on ±0; with -DMATHRI_TEST_SINH,
 * -DMATHRI_TEST_COSH and -DMATHRI_TEST_TANH, of a sinh, cosh and tanh, where NaN gives NaN, every
 * |x| >= 0x1.65a9fap6 (sinh, cosh) gives ±inf and +inf, ±inf give ±1 (tanh), and ±0 come back
 * (sinh, tanh); with -DMATHRI_TEST_ASINH, of an asinh, where NaN gives NaN, ±inf give ±inf and
 * ±0 come back; with -DMATHRI_TEST_ACOSH, of an acosh, where every input below 1 (-inf included)
 * gives NaN and +inf gives +inf; with -DMATHRI_TEST_ATANH, of an atanh, where every input outside
 * [-1, 1] gives NaN, ±1 give ±inf and ±0 come back.  Reports the largest error in ulp of the true value
 * (Flocq's ulp: the grid spacing at sin(x), 2^-149 below the normal range) and fails if it exceeds
 * 2^p.
 *
 * The double reference is within ~2^-52 relative of sin, i.e. ~2^-28 ulp of binary32: far below
 * what is measured here.  With -DLANES=L, the same of the SPMD FN_xL (tests/lanes32.h).
 * Build: see tools/check_c.py.
 */
#include <math.h>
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
#define REF cos
#define ZERO_KEPT 0
#elif defined MATHRI_TEST_TAN
#define REF tan
#define ZERO_KEPT 1
#elif defined MATHRI_TEST_EXP2
#define REF exp2
#define ZERO_KEPT 0
#define OVF 128.0f
#elif defined MATHRI_TEST_EXP
#define REF exp
#define ZERO_KEPT 0
#define OVF 0x1.62e43p6f
#elif defined MATHRI_TEST_LOG2
#define REF log2
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_LOG
#define REF log
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_ATAN
#define REF atan
#define ZERO_KEPT 1
#define ATAN_SPECIALS 1
#elif defined MATHRI_TEST_ASIN
#define REF asin
#define ZERO_KEPT 1
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_ACOS
#define REF acos
#define ZERO_KEPT 0
#define ARC_SPECIALS 1
#elif defined MATHRI_TEST_SINH
#define REF sinh
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0xff800000u
#define HYP_OVF 0x1.65a9fap6f
#elif defined MATHRI_TEST_COSH
#define REF cosh
#define ZERO_KEPT 0
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0x7f800000u
#define HYP_OVF 0x1.65a9fap6f
#elif defined MATHRI_TEST_TANH
#define REF tanh
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x3f800000u
#define HYP_NEG 0xbf800000u
#elif defined MATHRI_TEST_ASINH
#define REF asinh
#define ZERO_KEPT 1
#define HYP_SPECIALS 1
#define HYP_POS 0x7f800000u
#define HYP_NEG 0xff800000u
#elif defined MATHRI_TEST_ACOSH
#define REF acosh
#define ZERO_KEPT 0
#define ACOSH_SPECIALS 1
#elif defined MATHRI_TEST_ATANH
#define REF atanh
#define ZERO_KEPT 1
#define ATANH_SPECIALS 1
#else
#define REF sin
#define ZERO_KEPT 1
#endif

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static double ulp32(double v) {
  double a = fabs(v);
  if (a < 0x1p-126) return 0x1p-149;
  int e;
  frexp(a, &e); /* a = m 2^e, m in [0.5, 1) */
  return ldexp(1.0, e - 1 - 23);
}

static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* The indexes: v < top is the word v, top <= v < 2 top the word v - top negated, and the indexes
 * up to nv (a multiple of LANES) pad. */
static uint64_t top, nv;
#define NV nv
static uint32_t word_of(uint64_t v) {
  return v < top ? (uint32_t)v : v < 2 * top ? (uint32_t)(v - top) | 0x80000000u : 0;
}
#include "lanes32.h"

typedef struct { uint64_t lo, hi; double worst; uint32_t worst_x; uint64_t n, nonfinite, special; } job;

static void *run(void *arg) {
  job *j = arg;
  evalbuf b = {0};
  for (uint64_t k = j->lo; k < j->hi; k++) {
    uint64_t v = v_at(k);
    if (v >= 2 * top) continue;
    uint32_t w = word_of(v);
    float x = f_of(w);
    float y = eval_at(&b, k);
    j->n++;
#ifdef OVF
    if (!isfinite(x)) {
      uint32_t want = isnan(x) ? 0 : (x > 0 ? 0x7f800000u : 0);
      if (isnan(x) ? !isnan(y) : u_of(y) != want) j->special++;
      continue;
    }
    if (x >= OVF) { if (u_of(y) != 0x7f800000u) j->special++; continue; }
#elif defined LOG_SPECIALS
    if (isnan(x) || x < 0) { if (!isnan(y)) j->special++; continue; }
    if (x == 0) { if (u_of(y) != 0xff800000u) j->special++; continue; }
    if (isinf(x)) { if (u_of(y) != 0x7f800000u) j->special++; continue; }
#elif defined ATAN_SPECIALS
    if (isnan(x)) { if (!isnan(y)) j->special++; continue; }
    if (isinf(x)) { if (u_of(y) != (x > 0 ? 0x3fc90fdbu : 0xbfc90fdbu)) j->special++; continue; }
#elif defined ARC_SPECIALS
    if (!(fabsf(x) <= 1)) { if (!isnan(y)) j->special++; continue; }
#elif defined HYP_SPECIALS
    if (isnan(x)) { if (!isnan(y)) j->special++; continue; }
#ifdef HYP_OVF
    if (fabsf(x) >= HYP_OVF) { if (u_of(y) != (x > 0 ? HYP_POS : HYP_NEG)) j->special++; continue; }
#else
    if (isinf(x)) { if (u_of(y) != (x > 0 ? HYP_POS : HYP_NEG)) j->special++; continue; }
#endif
#elif defined ACOSH_SPECIALS
    if (!(x >= 1)) { if (!isnan(y)) j->special++; continue; }
    if (isinf(x)) { if (u_of(y) != 0x7f800000u) j->special++; continue; }
#elif defined ATANH_SPECIALS
    if (!(fabsf(x) <= 1)) { if (!isnan(y)) j->special++; continue; }
    if (fabsf(x) == 1) { if (u_of(y) != (x > 0 ? 0x7f800000u : 0xff800000u)) j->special++; continue; }
#else
    if (!isfinite(x)) { if (!isnan(y)) j->special++; continue; }
#endif
    if (ZERO_KEPT && x == 0 && u_of(y) != w) { j->special++; continue; }
    if (!isfinite(y)) { j->nonfinite++; continue; }
    double r = REF((double)x);
    double e = fabs((double)y - r) / ulp32(r);
    if (e > j->worst) { j->worst = e; j->worst_x = w; }
  }
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s M p [threads]\n", argv[0]); return 2; }
  int full = strcmp(argv[1], "full") == 0;
  float M = full ? 0 : strtof(argv[1], NULL);
  int p = atoi(argv[2]);
  int T = argc > 3 ? atoi(argv[3]) : 8;
  top = full ? 0x80000000u : (uint64_t)u_of(M) + 1; /* words 0 .. bits(M) inclusive */
  nv = (2 * top + LANES - 1) / LANES * LANES;
  job *jobs = calloc(T, sizeof *jobs);
  pthread_t *th = calloc(T, sizeof *th);
  for (int i = 0; i < T; i++) {
    jobs[i].lo = nv * (uint64_t)i / (uint64_t)T;
    jobs[i].hi = nv * (uint64_t)(i + 1) / (uint64_t)T;
    pthread_create(&th[i], NULL, run, &jobs[i]);
  }
  double worst = 0; uint32_t wx = 0; uint64_t n = 0, nf = 0, sp = 0;
  for (int i = 0; i < T; i++) {
    pthread_join(th[i], NULL);
    n += jobs[i].n; nf += jobs[i].nonfinite; sp += jobs[i].special;
    if (jobs[i].worst > worst) { worst = jobs[i].worst; wx = jobs[i].worst_x; }
  }
  float xw = f_of(wx);
  printf("%llu inputs, %llu non-finite results, %llu wrong specials, max error %.4f ulp at x = %a "
         "(0x%08x); bound 2^%d = %g\n", (unsigned long long)n, (unsigned long long)nf,
         (unsigned long long)sp, worst, xw, wx, p, ldexp(1.0, p));
  return (nf == 0 && sp == 0 && worst <= ldexp(1.0, p)) ? 0 : 1;
}
