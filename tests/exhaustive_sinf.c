/* Exhaustive check of a generated binary32 sin against MPFR, over every finite float with |x| <= M,
 * or over all 2^32 words when M is "full": then NaN and infinities must give NaN, and ±0 must come
 * back bit for bit.  With -DMATHRI_TEST_COS, of a cos (no clause on ±0: cos(±0) = 1 is checked like
 * any other value); with -DMATHRI_TEST_TAN, of a tan; with -DMATHRI_TEST_EXP2, of an exp2, where
 * +inf gives +inf, -inf gives +0 and every x >= 128 must give +inf; with -DMATHRI_TEST_EXP, likewise
 * of an exp, with every x >= 0x1.62e43p6 (the least float above 128 log 2) giving +inf; with
 * -DMATHRI_TEST_LOG2, of a log2, where ±0 give -inf, x < 0 and -inf give NaN and +inf gives +inf;
 * with -DMATHRI_TEST_LOG, likewise of a log; with -DMATHRI_TEST_ATAN, of an atan, where ±inf give
 * ±RN(π/2) and ±0 come back; with -DMATHRI_TEST_ASIN, of an asin, where every input but the finite
 * ones of [-1, 1] gives NaN and ±0 come back; with -DMATHRI_TEST_ACOS, likewise of an acos, with no
 * clause on ±0; with -DMATHRI_TEST_SINH, -DMATHRI_TEST_COSH and -DMATHRI_TEST_TANH, of a sinh, cosh
 * and tanh, where NaN gives NaN, every |x| >= 0x1.65a9fap6 (sinh, cosh) gives ±inf and +inf, ±inf
 * give ±1 (tanh, and erf with -DMATHRI_TEST_ERF), and ±0 come back (sinh, tanh, erf); with
 * -DMATHRI_TEST_ERFC, of an erfc, where NaN gives NaN, +inf gives +0 and -inf gives 2; with
 * -DMATHRI_TEST_ASINH, of an asinh (and cbrt with -DMATHRI_TEST_CBRT), where NaN gives NaN, ±inf
 * give ±inf and ±0 come back; with
 * -DMATHRI_TEST_ACOSH, of an acosh, where every
 * input below 1 (-inf included) gives NaN and +inf gives +inf; with -DMATHRI_TEST_ATANH, of an
 * atanh, where every input outside [-1, 1] gives NaN, ±1 give ±inf and ±0 come back; with
 * -DMATHRI_TEST_EXP10, as for exp, every x >= 0x1.344136p5 (the least float above 128 log10 2)
 * giving +inf; with -DMATHRI_TEST_EXPM1 (EXP2M1, EXP10M1), of an expm1 (exp2m1, exp10m1), where
 * +inf and every x from the overflow threshold of exp (exp2, exp10) up give +inf, -inf gives -1 and
 * ±0 come back; with -DMATHRI_TEST_LOG10, as for log; with -DMATHRI_TEST_LOG1P (LOG2P1, LOG10P1),
 * of a log1p (log2p1, log10p1), where every input below -1 (-inf included) gives NaN, -1 gives -inf,
 * +inf gives +inf and ±0 come back; with -DMATHRI_TEST_ATANPI, of an atanpi, where ±inf give ±1/2;
 * with -DMATHRI_TEST_ASINPI and -DMATHRI_TEST_ACOSPI, as for asin and acos; with
 * -DMATHRI_TEST_TGAMMA, of a tgamma, where NaN, -inf and the negative integers give NaN, ±0 give
 * ±inf and +inf gives +inf, every other |x| <= 2^-128 and every x >= 0x1.18522p5 ±inf or ±FLT_MAX,
 * and every x to -48 a zero or the least subnormal of the sign of Gamma(x) (the table stops there);
 * with -DMATHRI_TEST_LGAMMA, of an lgamma, where NaN gives NaN, ±0, the negative integers (-inf
 * included) and +inf give +inf, and every finite x >= 0x1.895f1cp121 +inf or FLT_MAX; with
 * -DMATHRI_TEST_RSQRT, of an rsqrt, where NaN and every input below -0 (-inf included) give NaN,
 * ±0 give ±inf and +inf gives +0. Reports the
 * largest error in ulp of the true value (Flocq's ulp: the grid spacing at sin(x), 2^-149 below the
 * normal range) and fails if it exceeds 2^p.
 *
 * The reference is the function's table (tests/reftab.h, -DREFTAB=\"sinf\" and so on, in the
 * directory $MATHRI_REFTAB), made with MPFR: RN(f(x)) and the side of f(x), which tell the error to
 * within half an ulp.  A word whose error they do not place on one side of 2^p counts as undecided
 * and fails the run; the largest error is reported as its upper bound.
 * With -DLANES=L, the same of the SPMD FN_xL (tests/lanes32.h).
 * Build: see tools/check_c.py.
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
static int P;

#ifndef FN
#error "build with -DFN=<function name>"
#endif

#if defined MATHRI_TEST_COS
#define ZERO_KEPT 0
#elif defined MATHRI_TEST_TAN
#define ZERO_KEPT 1
#elif defined MATHRI_TEST_EXP2
#define ZERO_KEPT 0
#define OVF 128.0f
#elif defined MATHRI_TEST_EXP
#define ZERO_KEPT 0
#define OVF 0x1.62e43p6f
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
#define OVF 0x1.344136p5f
#elif defined MATHRI_TEST_EXPM1
#define ZERO_KEPT 1
#define OVF 0x1.62e43p6f
#define OVF_NEG 0xbf800000u
#elif defined MATHRI_TEST_EXP2M1
#define ZERO_KEPT 1
#define OVF 128.0f
#define OVF_NEG 0xbf800000u
#elif defined MATHRI_TEST_EXP10M1
#define ZERO_KEPT 1
#define OVF 0x1.344136p5f
#define OVF_NEG 0xbf800000u
#elif defined MATHRI_TEST_LOG10
#define ZERO_KEPT 0
#define LOG_SPECIALS 1
#elif defined MATHRI_TEST_LOG1P || defined MATHRI_TEST_LOG2P1 || defined MATHRI_TEST_LOG10P1
#define ZERO_KEPT 1
#define LOG1P_SPECIALS 1
#elif defined MATHRI_TEST_TGAMMA
#define ZERO_KEPT 0
#define TGAMMA_SPECIALS 1
#elif defined MATHRI_TEST_LGAMMA
#define ZERO_KEPT 0
#define LGAMMA_SPECIALS 1
#elif defined MATHRI_TEST_RSQRT
#define ZERO_KEPT 0
#define RSQRT_SPECIALS 1
#else
#define ZERO_KEPT 1
#endif

#ifndef OVF_NEG
#define OVF_NEG 0u
#endif

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* The indexes: v < top is the word v, top <= v < 2 top the word v - top negated, and the indexes
 * up to nv (a multiple of LANES) pad. */
static uint64_t top, nv;
#define NV nv
static uint32_t word_of(uint64_t v) {
  return v < top ? (uint32_t)v : v < 2 * top ? (uint32_t)(v - top) | 0x80000000u : 0;
}
#include "lanes32.h"
/* The index of a word: the inverse of word_of(v_at(k)). */
static int64_t index_of(uint32_t w) {
  uint64_t v = w & 0x7fffffffu;
  if (v >= top) return -1; /* outside the domain */
  v += w >> 31 ? top : 0;
  return (int64_t)(v % (NV / LANES) * LANES + v / (NV / LANES));
}

typedef struct {
  uint64_t lo, hi;
  double worst;
  uint32_t worst_x;
  uint64_t n, nonfinite, special, undecided;
} job;

static void *run(void *arg) {
  job *j = arg;
  evalbuf b = {0};
  SAMPLE32_FOR(k, j->lo, j->hi) {
    uint64_t v = v_at(k);
    if (v >= 2 * top) continue;
    uint32_t w = word_of(v);
    float x = f_of(w);
    float y = eval_at(&b, k);
    j->n++;
#ifdef OVF
    if (!isfinite(x)) {
      uint32_t want = isnan(x) ? 0 : (x > 0 ? 0x7f800000u : OVF_NEG);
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
#elif defined LOG1P_SPECIALS
    if (!(x >= -1)) { if (!isnan(y)) j->special++; continue; }
    if (x == -1) { if (u_of(y) != 0xff800000u) j->special++; continue; }
    if (isinf(x)) { if (u_of(y) != 0x7f800000u) j->special++; continue; }
#elif defined TGAMMA_SPECIALS
    if (isnan(x) || (x < 0 && x == floorf(x))) { if (!isnan(y)) j->special++; continue; }
    /* ±0 and +inf give ±inf; elsewhere |Gamma(x)| is above the largest binary32: inf, or the
     * largest binary32 where the mode rounds toward zero (both faithful) */
    if (x >= 0x1.18522p5f || fabsf(x) <= 0x1p-128f) {
      uint32_t s = signbit(x) ? 0x80000000u : 0, a = u_of(y) & 0x7fffffffu;
      if ((u_of(y) & 0x80000000u) != s ||
          (a != 0x7f800000u && (x == 0 || isinf(x) || a != 0x7f7fffffu)))
        j->special++;
      continue;
    }
    /* to -48 (past the table), |Gamma(x)| < 2^-170: 0 or the least subnormal, of the sign of
     * Gamma(x), (-1)^floor(x) */
    if (x <= -48) {
      if ((u_of(y) & ~1u) != (((int64_t)floorf(x) & 1) ? 0x80000000u : 0)) j->special++;
      continue;
    }
#elif defined LGAMMA_SPECIALS
    if (isnan(x)) { if (!isnan(y)) j->special++; continue; }
    if (x == 0 || (x < 0 && x == floorf(x))) {
      if (u_of(y) != 0x7f800000u) j->special++;
      continue;
    }
    /* past the largest binary32: inf, or the largest binary32 in RD and RZ (both faithful) */
    if (x >= 0x1.895f1cp121f) {
      if (u_of(y) != 0x7f800000u && (isinf(x) || u_of(y) != 0x7f7fffffu)) j->special++;
      continue;
    }
#elif defined RSQRT_SPECIALS
    if (!(x >= 0)) { if (!isnan(y)) j->special++; continue; }
    if (x == 0) {
      if (u_of(y) != (signbit(x) ? 0xff800000u : 0x7f800000u)) j->special++;
      continue;
    }
    if (isinf(x)) { if (u_of(y) != 0) j->special++; continue; }
#else
    if (!isfinite(x)) { if (!isnan(y)) j->special++; continue; }
#endif
    if (ZERO_KEPT && x == 0 && u_of(y) != w) { j->special++; continue; }
    if (!isfinite(y)) { j->nonfinite++; continue; }
    float rn;
    int side;
    double e;
    if (!reftab_get(&tab, x, &rn, &side)) { j->undecided++; continue; }
    int verdict = reftab_within(rn, side, y, P, &e);
    if (verdict == 0) j->undecided++;
    if (verdict < 0 && e <= ldexp(1.0, P)) e = nextafter(ldexp(1.0, P), INFINITY); /* surely over */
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
  P = p;
  reftab_load(&tab, REFTAB);
  top = full ? 0x80000000u : (uint64_t)u_of(M) + 1; /* words 0 .. bits(M) inclusive */
  nv = (2 * top + LANES - 1) / LANES * LANES;
  sample32_init(nv, index_of);
  job *jobs = calloc(T, sizeof *jobs);
  pthread_t *th = calloc(T, sizeof *th);
  for (int i = 0; i < T; i++) {
    jobs[i].lo = nv * (uint64_t)i / (uint64_t)T;
    jobs[i].hi = nv * (uint64_t)(i + 1) / (uint64_t)T;
    pthread_create(&th[i], NULL, run, &jobs[i]);
  }
  double worst = 0; uint32_t wx = 0; uint64_t n = 0, nf = 0, sp = 0, und = 0;
  for (int i = 0; i < T; i++) {
    pthread_join(th[i], NULL);
    n += jobs[i].n; nf += jobs[i].nonfinite; sp += jobs[i].special; und += jobs[i].undecided;
    if (jobs[i].worst > worst) { worst = jobs[i].worst; wx = jobs[i].worst_x; }
  }
  float xw = f_of(wx);
  printf("%llu inputs, %llu non-finite results, %llu wrong specials, max error %.4f ulp at x = %a "
         "(0x%08x); bound 2^%d = %g\n", (unsigned long long)n, (unsigned long long)nf,
         (unsigned long long)sp, worst, xw, wx, p, ldexp(1.0, p));
  printf("reference: table %s (MPFR %s), %llu undecided\n", REFTAB, tab.h.mpfr,
         (unsigned long long)und);
  return (nf == 0 && sp == 0 && und == 0 && worst <= ldexp(1.0, p)) ? 0 : 1;
}
