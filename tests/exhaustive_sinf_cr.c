/* Exhaustive check of a correctly rounded binary32 sin: every one of the 2^32 words against MPFR's
 * sin rounded to binary32 (nearest-even, with binary32's subnormals), bit for bit.  NaN and
 * infinities must give NaN, and ±0 must come back as they are.  Build: see tools/check_c.sh.
 * With -DMATHRI_TEST_COS the same for cos, where ±0 give 1 as any finite word; with
 * -DMATHRI_TEST_TAN, for tan; with -DMATHRI_TEST_EXP2, for exp2, where +inf gives +inf and -inf
 * gives +0 (the finite words, overflow included, are checked like any other); with -DMATHRI_TEST_EXP,
 * likewise for exp.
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
#define ZERO_KEPT 0
#elif defined MATHRI_TEST_TAN
#define MPFR_REF mpfr_tan
#define ZERO_KEPT 1
#elif defined MATHRI_TEST_EXP2
#define MPFR_REF mpfr_exp2
#define ZERO_KEPT 0
#define EXP_SPECIALS 1
#elif defined MATHRI_TEST_EXP
#define MPFR_REF mpfr_exp
#define ZERO_KEPT 0
#define EXP_SPECIALS 1
#else
#define MPFR_REF mpfr_sin
#define ZERO_KEPT 1
#endif

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

typedef struct { uint64_t lo, hi, n, wrong, special; uint32_t first_wrong; } job;

static void *run(void *arg) {
  job *j = arg;
  /* binary32's exponent range: the result of mpfr_subnormalize is then exactly RN to binary32 */
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  mpfr_t x, y;
  mpfr_init2(x, 24);
  mpfr_init2(y, 24);
  for (uint64_t u = j->lo; u < j->hi; u++) {
    uint32_t w = (uint32_t)u;
    float xf = f_of(w);
    float yf = FN(xf);
    j->n++;
#ifdef EXP_SPECIALS
    if (!isfinite(xf)) {
      uint32_t want = isnan(xf) ? 0 : (xf > 0 ? 0x7f800000u : 0);
      if (isnan(xf) ? !isnan(yf) : u_of(yf) != want) j->special++;
      continue;
    }
#else
    if (!isfinite(xf)) { if (!isnan(yf)) j->special++; continue; }
#endif
    if (ZERO_KEPT && xf == 0) { if (u_of(yf) != w) j->special++; continue; }
    mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
    int inex = MPFR_REF(y, x, MPFR_RNDN);
    mpfr_subnormalize(y, inex, MPFR_RNDN);
    float want = mpfr_get_flt(y, MPFR_RNDN); /* exact */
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
  uint64_t n = 0, wrong = 0, sp = 0;
  uint32_t fw = 0;
  for (int c = 0; c < C; c++) {
    n += jobs[c].n; sp += jobs[c].special;
    if (jobs[c].wrong && !wrong) fw = jobs[c].first_wrong;
    wrong += jobs[c].wrong;
  }
  printf("%llu inputs, %llu wrong specials, %llu not correctly rounded", (unsigned long long)n,
         (unsigned long long)sp, (unsigned long long)wrong);
  if (wrong) printf(" (first at 0x%08x)", fw);
  printf("\n");
  return (sp == 0 && wrong == 0) ? 0 : 1;
}
