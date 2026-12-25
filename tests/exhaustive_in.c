/* Exhaustive check of a binary32 interval version mathri_<f>_in: on every one of the 2^32 words, the
 * result [lo, hi] against f(x) rounded down and up to binary32 (with binary32's subnormals and
 * overflow: RU above the largest finite value is +inf).
 *
 * An inexact f(x) must give exactly lo = RD(f(x)) and hi = RU(f(x)), bit for bit.  An exact f(x)
 * (the table's side 0, or MPFR's result in both directions exact) should give
 * lo = hi = f(x) bit for bit; [f(x)⁻, f(x)] and [f(x), f(x)⁺] keep the promise too and are only
 * counted.  A NaN f(x) must give NaN at both ends.
 *
 * RD and RU come from the function's table (tests/reftab.h, -DREFTAB=\"sinf\" and so on, in the
 * directory $MATHRI_REFTAB, made with MPFR): RN(f(x)) and the side of f(x).  MPFR decides the words
 * outside the table (non-finite x, and x outside the function's domain), where it is immediate.
 * At the zeros and poles of sinpi, cospi and tanpi, [r, r] with r the IEEE word (tests/pif_ieee.h).
 *
 * Build: -DFN=name, the family as in tests/exhaustive_sinf_cr.c (-DMATHRI_TEST_EXP, ...; sin by
 * default), -DLANES=L for the SPMD FN_xL.  Usage: exhaustive_in THREADS
 * With -DMATHRI_TEST_RMODE=<FE_UPWARD, FE_DOWNWARD or FE_TOWARDZERO> (and -frounding-math) the
 * function runs in that rounding mode, and the harness around it in round-to-nearest: for an
 * interval version printed without the rounding-mode guard.
 * MATHRI_TEST_SAMPLE=N in the environment: on a sample of the words only (tests/sample32.h).
 */
#include <math.h>
#include <mpfr.h>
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
#ifndef LANES
#define LANES 1
#endif

#include "mpfr_ref.h"
#include "pif_ieee.h"

#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)

#ifdef MATHRI_TEST_RMODE
#include <fenv.h>
#define IN_MODE(T, e) ({ fesetround(MATHRI_TEST_RMODE); T in_r_ = (e); fesetround(FE_TONEAREST); in_r_; })
#else
#define IN_MODE(T, e) (e)
#endif

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* The result on lane l of the call at k0 (LANES consecutive words). */
typedef struct { uint32_t w0; int ok; float lo[LANES], hi[LANES]; } evalbuf;
static void eval_at(evalbuf *b, uint32_t w, float *lo, float *hi) {
#if LANES == 1
  (void)b;
  mathri_f32_in r = IN_MODE(mathri_f32_in, FN(f_of(w)));
  *lo = r.lo;
  *hi = r.hi;
#else
  uint32_t w0 = w - w % LANES;
  if (!b->ok || b->w0 != w0) {
    CAT(mathri_f32x, LANES) x = {0};
    for (int l = 0; l < LANES; l++) x[l] = f_of(w0 + (uint32_t)l);
    CAT(CAT(mathri_f32x, LANES), _in) r = IN_MODE(CAT(CAT(mathri_f32x, LANES), _in), CAT(FN, CAT(_x, LANES))(x));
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
  SAMPLE32_FOR(k, j->lo, j->hi) {
    uint32_t w = (uint32_t)k;
    float xf = f_of(w), lo, hi;
    eval_at(&b, w, &lo, &hi);
    j->n++;
    float rd, ru;
    int exact = 0, nan = 0;
    float rn;
    int side;
    if (reftab_get(&tab, xf, &rn, &side)) {
      reftab_dir(rn, side, &rd, &ru);
      exact = side == 0;
    } else {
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
#ifdef PIF_KIND
    /* the zeros and poles of sinpi, cospi and tanpi: [r, r] with r their IEEE word */
    int64_t sw = isfinite(xf) ? pif_special(PIF_KIND, xf) : -1;
    if (sw >= 0) { rd = ru = f_of((uint32_t)sw); nan = 0; exact = 1; }
#endif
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
  reftab_load(&tab, REFTAB);
  int C = 64 * T; /* chunks, interleaved over the threads for balance */
  job *jobs = calloc(C, sizeof *jobs);
  pthread_t *th = calloc(T, sizeof *th);
  uint64_t total = (uint64_t)1 << 32;
  sample32_init(total, sample32_word);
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
  printf(", %llu exact results not tight; %llu through MPFR, the rest by the table %s (MPFR %s)\n",
         (unsigned long long)loose, (unsigned long long)mp, REFTAB, tab.h.mpfr);
  return wrong == 0 ? 0 : 1;
}
