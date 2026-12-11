/* Exhaustive check of a binary32 interval version mathri_<f>_in: on every one of the 2^32 words, the
 * result [lo, hi] against f(x) rounded down and up to binary32 (with binary32's subnormals and
 * overflow: RU above the largest finite value is +inf).
 *
 * An inexact f(x) must give exactly lo = RD(f(x)) and hi = RU(f(x)), bit for bit.  An exact f(x)
 * (MPFR's result in both directions exact; the special inputs among them) should give
 * lo = hi = f(x) bit for bit; [f(x)⁻, f(x)] and [f(x), f(x)⁺] keep the promise too and are only
 * counted.  A NaN f(x) must give NaN at both ends.
 *
 * libm's double function settles most words: it is within 2^-48 relative of f(x), far inside the
 * margin of 2^-20 binary32 ulp taken around it, so when no binary32 lies within the margin, the
 * binary32 values around it are RD and RU.  MPFR decides the rest.
 *
 * Build: -DFN=name, the family as in tests/exhaustive_sinf_cr.c (-DMATHRI_TEST_EXP, ...; sin by
 * default), -DLANES=L for the SPMD FN_xL.  Usage: exhaustive_in THREADS
 */
#include <float.h>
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
#ifndef LANES
#define LANES 1
#endif

#if defined MATHRI_TEST_COS
#define MPFR_REF mpfr_cos
#define REF_D cos
#elif defined MATHRI_TEST_TAN
#define MPFR_REF mpfr_tan
#define REF_D tan
#elif defined MATHRI_TEST_EXP2
#define MPFR_REF mpfr_exp2
#define REF_D exp2
#elif defined MATHRI_TEST_EXP
#define MPFR_REF mpfr_exp
#define REF_D exp
#elif defined MATHRI_TEST_LOG2
#define MPFR_REF mpfr_log2
#define REF_D log2
#elif defined MATHRI_TEST_LOG
#define MPFR_REF mpfr_log
#define REF_D log
#elif defined MATHRI_TEST_ATAN
#define MPFR_REF mpfr_atan
#define REF_D atan
#elif defined MATHRI_TEST_ASIN
#define MPFR_REF mpfr_asin
#define REF_D asin
#elif defined MATHRI_TEST_ACOS
#define MPFR_REF mpfr_acos
#define REF_D acos
#elif defined MATHRI_TEST_SINH
#define MPFR_REF mpfr_sinh
#define REF_D sinh
#elif defined MATHRI_TEST_COSH
#define MPFR_REF mpfr_cosh
#define REF_D cosh
#elif defined MATHRI_TEST_TANH
#define MPFR_REF mpfr_tanh
#define REF_D tanh
#elif defined MATHRI_TEST_ASINH
#define MPFR_REF mpfr_asinh
#define REF_D asinh
#elif defined MATHRI_TEST_ACOSH
#define MPFR_REF mpfr_acosh
#define REF_D acosh
#elif defined MATHRI_TEST_ATANH
#define MPFR_REF mpfr_atanh
#define REF_D atanh
#else
#define MPFR_REF mpfr_sin
#define REF_D sin
#endif

#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static double ulp32(double v) {
  double a = fabs(v);
  if (a < 0x1p-126) return 0x1p-149;
  int e;
  frexp(a, &e);
  return ldexp(1.0, e - 1 - 23);
}

/* RD and RU of f(x) from libm's r, if no binary32 lies within the margin around r (then f(x) is
 * inexact). */
static int settled(double r, float *rd, float *ru) {
  if (isnan(r) || isinf(r)) return 0; /* exact infinities (log of ±0) through MPFR */
  if (r > FLT_MAX) { *rd = FLT_MAX; *ru = INFINITY; return 1; }
  if (r < -FLT_MAX) { *rd = -INFINITY; *ru = -FLT_MAX; return 1; }
  double m = 0x1p-20 * ulp32(r);
  float c = (float)r;
  if ((double)c < r - m) { *rd = c; *ru = nextafterf(c, INFINITY); }
  else if ((double)c > r + m) { *ru = c; *rd = nextafterf(c, -INFINITY); }
  else return 0;
  /* a zero below a positive value is +0, above a negative one -0 */
  if (*rd == 0) *rd = 0.0f;
  if (*ru == 0) *ru = -0.0f;
  return 1;
}

/* The result on lane l of the call at k0 (LANES consecutive words). */
typedef struct { uint32_t w0; int ok; float lo[LANES], hi[LANES]; } evalbuf;
static void eval_at(evalbuf *b, uint32_t w, float *lo, float *hi) {
#if LANES == 1
  (void)b;
  mathri_f32_in r = FN(f_of(w));
  *lo = r.lo;
  *hi = r.hi;
#else
  uint32_t w0 = w - w % LANES;
  if (!b->ok || b->w0 != w0) {
    CAT(mathri_f32x, LANES) x;
    for (int l = 0; l < LANES; l++) x[l] = f_of(w0 + (uint32_t)l);
    CAT(CAT(mathri_f32x, LANES), _in) r = CAT(FN, CAT(_x, LANES))(x);
    for (int l = 0; l < LANES; l++) { b->lo[l] = r.lo[l]; b->hi[l] = r.hi[l]; }
    b->w0 = w0;
    b->ok = 1;
  }
  *lo = b->lo[w % LANES];
  *hi = b->hi[w % LANES];
#endif
}

typedef struct { uint64_t lo, hi, n, wrong, loose, mpfr; uint32_t first_wrong; } job;

static void *run(void *arg) {
  job *j = arg;
  /* binary32's exponent range: mpfr_subnormalize then rounds exactly as binary32 does */
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  mpfr_t x, y;
  mpfr_init2(x, 24);
  mpfr_init2(y, 24);
  evalbuf b = {0};
  for (uint64_t k = j->lo; k < j->hi; k++) {
    uint32_t w = (uint32_t)k;
    float xf = f_of(w), lo, hi;
    eval_at(&b, w, &lo, &hi);
    j->n++;
    float rd, ru;
    int exact = 0, nan = 0;
    if (!isfinite(xf) || !settled(REF_D((double)xf), &rd, &ru)) {
      j->mpfr++;
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      int i1 = MPFR_REF(y, x, MPFR_RNDD);
      i1 = mpfr_subnormalize(y, i1, MPFR_RNDD);
      rd = mpfr_get_flt(y, MPFR_RNDN); /* exact */
      nan = mpfr_nan_p(y);
      int i2 = MPFR_REF(y, x, MPFR_RNDU);
      i2 = mpfr_subnormalize(y, i2, MPFR_RNDU);
      ru = mpfr_get_flt(y, MPFR_RNDN);
      exact = i1 == 0 && i2 == 0;
    }
    int ok;
    if (nan) ok = isnan(lo) && isnan(hi);
    else if (u_of(lo) == u_of(rd) && u_of(hi) == u_of(ru)) ok = 1;
    else if (exact) {
      /* f(x) = rd = ru: [f⁻, f] or [f, f⁺] by value */
      ok = (lo == rd && hi == nextafterf(rd, INFINITY)) || (hi == rd && lo == nextafterf(rd, -INFINITY));
      if (ok) j->loose++;
    } else ok = 0;
    if (!ok) {
      if (j->wrong == 0) j->first_wrong = w;
      j->wrong++;
    }
  }
  mpfr_clears(x, y, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

#define STR2(x) #x
#define STR(x) STR2(x)

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 8;
  int C = 64 * T; /* chunks, interleaved over the threads for balance */
  job *jobs = calloc(C, sizeof *jobs);
  pthread_t *th = calloc(T, sizeof *th);
  uint64_t total = (uint64_t)1 << 32;
  for (int c = 0; c < C; c++) {
    /* chunks of whole calls */
    jobs[c].lo = total * c / C / LANES * LANES;
    jobs[c].hi = total * (c + 1) / C / LANES * LANES;
  }
  for (int base = 0; base < C; base += T) {
    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, run, &jobs[base + i]);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
  }
  uint64_t n = 0, wrong = 0, loose = 0, mp = 0;
  uint32_t fw = 0;
  for (int c = 0; c < C; c++) {
    n += jobs[c].n; loose += jobs[c].loose; mp += jobs[c].mpfr;
    if (jobs[c].wrong && !wrong) fw = jobs[c].first_wrong;
    wrong += jobs[c].wrong;
  }
  printf("%s (x%d): %llu inputs, %llu wrong", STR(FN), LANES, (unsigned long long)n,
         (unsigned long long)wrong);
  if (wrong) printf(" (first at 0x%08x)", fw);
  printf(", %llu exact results not tight; %llu through MPFR\n", (unsigned long long)loose,
         (unsigned long long)mp);
  return wrong == 0 ? 0 : 1;
}
