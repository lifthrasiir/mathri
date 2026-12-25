/* Exhaustive check of a correctly rounded binary32 function in the directed rounding modes: on every
 * one of the 2^32 words, FN(x) called in round-down, round-up and round-toward-zero against f(x)
 * rounded in that mode to binary32 (with binary32's subnormals and overflow: RU above the largest
 * finite value is +inf, RD and RZ give the largest finite value), bit for bit; a NaN f(x) must give a
 * NaN. It also checks that the call leaves the caller's mode as it was.
 *
 * RD and RU come from the function's table (tests/reftab.h, -DREFTAB=\"expf\" and so on, in the
 * directory $MATHRI_REFTAB, made with MPFR): RN(f(x)) and the side of f(x); RZ is RD above zero and
 * RU below. MPFR decides the words outside the table, as in tests/exhaustive_in.c. At the zeros and
 * poles of sinpi, cospi and tanpi, every mode gives the IEEE word (tests/pif_ieee.h); past the table of
 * tgamma (x >= 36, x <= -48) the result is the overflow, or a zero or the least subnormal.
 *
 * Build: -DFN=name, the family as in tests/exhaustive_in.c (-DMATHRI_TEST_EXP, ...), -DLANES=L for
 * the SPMD FN_xL, and -frounding-math.  Usage: exhaustive_dir THREADS
 * MATHRI_TEST_SAMPLE=N in the environment: on a sample of the words only (tests/sample32.h).
 */
#include <fenv.h>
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

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static const int modes[3] = {FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *const mode_names[3] = {"RD", "RU", "RZ"};

/* The result on the word w in the current mode (LANES consecutive words per call). */
typedef struct { uint32_t w0; int ok; float y[LANES]; } evalbuf;
static float eval_at(evalbuf *b, uint32_t w) {
#if LANES == 1
  (void)b;
  return FN(f_of(w));
#else
  uint32_t w0 = w - w % LANES;
  if (!b->ok || b->w0 != w0) {
    CAT(mathri_f32x, LANES) x = {0};
    for (int l = 0; l < LANES; l++) x[l] = f_of(w0 + (uint32_t)l);
    CAT(mathri_f32x, LANES) r = CAT(FN, CAT(_x, LANES))(x);
    for (int l = 0; l < LANES; l++) b->y[l] = r[l];
    b->w0 = w0;
    b->ok = 1;
  }
  return b->y[w % LANES];
#endif
}

typedef struct {
  uint64_t lo, hi, n, wrong, mpfr, lost;
  uint32_t first_wrong;
  int first_mode;
} job;

static void *run(void *arg) {
  job *j = arg;
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  mpfr_t x, y;
  mpfr_init2(x, 24);
  mpfr_init2(y, 24);
  for (int m = 0; m < 3; m++) {
    evalbuf b = {0};
    SAMPLE32_FOR(k, j->lo, j->hi) {
      uint32_t w = (uint32_t)k;
      float xf = f_of(w);
      fesetround(modes[m]);
      float r = eval_at(&b, w);
      if (fegetround() != modes[m]) j->lost++;
      fesetround(FE_TONEAREST);
      j->n++;
      float rd, ru, rn;
      int side, nan = 0;
      if (reftab_get(&tab, xf, &rn, &side)) {
        reftab_dir(rn, side, &rd, &ru);
#ifdef MATHRI_TEST_TGAMMA
      /* past the table of tgamma: from 36 on Gamma(x) overflows, and to -48 it is below 2^-170 in
       * magnitude, of the sign (-1)^floor(x), and NaN at the integers */
      } else if (xf >= 36 && isfinite(xf)) {
        rd = 0x1.fffffep127f;
        ru = INFINITY;
      } else if (xf <= -48 && isfinite(xf)) {
        if (xf == floorf(xf)) {
          nan = 1;
          rd = ru = NAN;
        } else if ((int64_t)floorf(xf) & 1) {
          rd = -0x1p-149f;
          ru = -0.0f;
        } else {
          rd = 0.0f;
          ru = 0x1p-149f;
        }
#endif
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
      }
#ifdef PIF_KIND
      /* the zeros and poles of sinpi, cospi and tanpi: their IEEE words in every mode */
      int64_t sw = isfinite(xf) ? pif_special(PIF_KIND, xf) : -1;
      if (sw >= 0) rd = ru = f_of((uint32_t)sw);
#endif
      /* toward zero: down above zero, up below (the zeros of reftab_dir carry the side) */
      float want = m == 0 ? rd : m == 1 ? ru : (signbit(rd) ? ru : rd);
      int ok = nan || isnan(want) ? isnan(r) : u_of(r) == u_of(want);
      if (!ok) {
        if (j->wrong == 0) { j->first_wrong = w; j->first_mode = m; }
        j->wrong++;
      }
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
    jobs[c].lo = total * c / C / LANES * LANES;
    jobs[c].hi = total * (c + 1) / C / LANES * LANES;
  }
  for (int base = 0; base < C; base += T) {
    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, run, &jobs[base + i]);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
  }
  uint64_t n = 0, wrong = 0, mp = 0, lost = 0;
  uint32_t fw = 0;
  int fm = 0;
  for (int c = 0; c < C; c++) {
    n += jobs[c].n; mp += jobs[c].mpfr; lost += jobs[c].lost;
    if (jobs[c].wrong && !wrong) { fw = jobs[c].first_wrong; fm = jobs[c].first_mode; }
    wrong += jobs[c].wrong;
  }
  printf("%s (x%d) in RD, RU, RZ: %llu calls, %llu wrong", STR(FN), LANES, (unsigned long long)n,
         (unsigned long long)wrong);
  if (wrong) printf(" (first at 0x%08x in %s)", fw, mode_names[fm]);
  if (lost) printf(", %llu calls changed the mode", (unsigned long long)lost);
  printf("; %llu through MPFR, the rest by the table %s (MPFR %s)\n", (unsigned long long)mp, REFTAB,
         tab.h.mpfr);
  return wrong == 0 && lost == 0 ? 0 : 1;
}
