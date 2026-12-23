/* The floating-point exception flags of a binary32 function FN on every input word, against C's
 * Annex F (F.10): no flag but inexact on a quiet NaN; invalid exactly where a non-NaN input gives a
 * NaN; divide-by-zero exactly at a pole (POLE, below), overflow exactly where a finite input
 * gives an infinity elsewhere; neither, nor invalid, anywhere else.  Inexact is not checked (F.10
 * leaves it unspecified), and neither is a signaling NaN input (unspecified without
 * FE_SNANS_ALWAYS_SIGNAL).  Underflow is required where the result is below 2^-126 and inexact
 * (the reference table REFTAB tells it, tests/reftab.h), and allowed anywhere else (an
 * undeserved underflow, which F.10 leaves unspecified).
 *
 * POLE: 0 none, 1 at +-0 (log, tgamma), 2 at +-1 (atanh), 3 at the odd multiples of 1/2 (tanpi),
 * 5 at -1 (log1p), 7 at +-0 and the negative integers (lgamma).
 * M: the words with |x| <= M only (a function of a bounded domain), 0 for all.
 *
 * With -DMATHRI_TEST_DIR (a function correctly rounded in every mode) FN is called in RD, RU and RZ
 * too, and overflow is required exactly where f(x) rounded in the mode with an unbounded exponent
 * exceeds the largest finite value: always where the result is infinite (correct in its mode, as
 * tests/exhaustive_dir.c checks: RN and RU give infinity only past the largest finite value, RD and
 * RZ never), and where it is that value as MPFR decides (MPFR_REF of tests/mpfr_ref.h: in RD and RZ,
 * whether f(x) reaches 2^128); underflow is required where the result in the mode is below 2^-126
 * and inexact.
 *
 * Usage: flags32 THREADS   Build: -DFN=name -DREFTAB=\"func\" [-DPOLE=k] [-DM=bound]
 * [-DMATHRI_TEST_DIR -DMATHRI_TEST_<FAMILY> -frounding-math, with MPFR] (tools/check_c.py).
 * MATHRI_TEST_SAMPLE=N in the environment: on a sample of the words only (tests/sample32.h).
 */
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"
#include "pool.h"
#include "reftab.h"
#include "sample32.h"
#ifdef MATHRI_TEST_DIR
#include <float.h>
#include <mpfr.h>
#include "mpfr_ref.h"
static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const mpfr_rnd_t rnds[4] = {MPFR_RNDN, MPFR_RNDD, MPFR_RNDU, MPFR_RNDZ};
#define NMODES 4
#else
#define NMODES 1
#endif

#ifndef FN
#error "build with -DFN=<function name>"
#endif
#ifndef POLE
#define POLE 0
#endif
#ifndef M
#define M 0
#endif
/* The flags: on x86 MXCSR's own (MinGW's fenv calls cost 100 ns, and its FE_* values are not
   MXCSR's bits), elsewhere fenv's. */
#if defined(__SSE2__) && (defined(__x86_64__) || defined(__i386__))
#include <xmmintrin.h>
enum { F_INV = 0x01, F_DZ = 0x04, F_OF = 0x08, F_UF = 0x10 };
#define FL_CLEAR() _mm_setcsr(_mm_getcsr() & ~0x3fu)
#define FL_TEST() ((int)_mm_getcsr())
#else
enum { F_INV = FE_INVALID, F_DZ = FE_DIVBYZERO, F_OF = FE_OVERFLOW, F_UF = FE_UNDERFLOW };
#define FL_CLEAR() feclearexcept(FE_ALL_EXCEPT)
#define FL_TEST() fetestexcept(FE_ALL_EXCEPT)
#endif
#define STR2(x) #x
#define STR(x) STR2(x)

float FN(float);

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static int pole(float x) {
  switch (POLE) {
  case 1: return x == 0;
  case 2: return fabsf(x) == 1;
  case 3: return fabsf(x) < 0x1p23f && fmodf(fabsf(x), 1) == 0.5f;
  case 5: return x == -1;
  case 7: return x == 0 || (x < 0 && x == floorf(x));
  default: return 0;
  }
}

/* The kinds of fault, and the flag each concerns. */
enum { MISS_INV, MISS_DZ, MISS_OF, MISS_UF, SPUR_INV, SPUR_DZ, SPUR_OF, NAN_FLAG, NKIND };
static const char *kind_name[NKIND] = {
  "missing invalid", "missing divbyzero", "missing overflow", "missing underflow",
  "spurious invalid", "spurious divbyzero", "spurious overflow", "a flag on a quiet NaN"};

static reftab tab;

typedef struct {
  uint64_t lo, hi;
  uint64_t n[NKIND];
  uint32_t first[NKIND];
  int first_mode[NKIND];
} job;

/* A fault of kind k at the word w in mode m (0 RN, then RD, RU, RZ). */
static void note(job *j, int k, uint32_t w, int m) {
  if (j->n[k]++ == 0) { j->first[k] = w; j->first_mode[k] = m; }
}

#ifdef MATHRI_TEST_DIR
/* APPROX64: |f(x)| within a few 2^-53 relative (tests/reftab.h), for the families that overflow,
   so that overflows() calls MPFR only near 2^128 (1 to 4 us a call, on 2^30 words in two modes). */
#if defined MATHRI_TEST_EXP || defined MATHRI_TEST_EXPM1
#define APPROX64(x) rt_exp(x)
#elif defined MATHRI_TEST_EXP2 || defined MATHRI_TEST_EXP2M1
#define APPROX64(x) rt_exp2(x)
#elif defined MATHRI_TEST_EXP10 || defined MATHRI_TEST_EXP10M1
#define APPROX64(x) rt_exp10(x)
#elif defined MATHRI_TEST_SINH || defined MATHRI_TEST_COSH
#define APPROX64(x) (0.5 * rt_exp(fabsf(x))) /* e^-2|x| is far below 2^-53 near overflow */
#elif defined MATHRI_TEST_TGAMMA
/* not an approximation: 2^200 where |Gamma(x)| surely exceeds 2^128 (x >= 36, |x| <= 2^-129), 1
   where it is surely below FLT_MAX (2^-127 <= |x|, x < 35), and 2^128 (MPFR decides) between */
#define APPROX64(x)                                                                         \
  ((x) >= 36 || fabsf(x) <= 0x1p-129f ? 0x1p200                                             \
   : fabsf(x) >= 0x1p-127f && (x) < 35 ? 1.0 : 0x1p128)
#endif

/* Whether f(x), rounded in mode m to 24 bits with an unbounded exponent, exceeds the largest
   finite binary32 in magnitude. */
static int overflows(float x, int m) {
#ifdef APPROX64
  /* 2^-20 apart from the threshold, the approximation decides in every mode: past 2^128 every
     rounding is at least 2^128, below FLT_MAX none exceeds it */
  double ap = fabs(APPROX64(x));
  if (ap >= 0x1.00001p128) return 1;
  if (ap <= 0x1.fffffp127) return 0;
#endif
  mpfr_t a, b;
  mpfr_init2(a, 24);
  mpfr_init2(b, 24);
  mpfr_set_flt(a, x, MPFR_RNDN);
  MPFR_REF(b, a, rnds[m]);
  int r = mpfr_cmpabs_ui(b, 0) > 0 && mpfr_number_p(b) &&
          mpfr_cmp_d(b, FLT_MAX) * (mpfr_sgn(b) > 0 ? 1 : -1) > 0;
  mpfr_clears(a, b, (mpfr_ptr)0);
  return r;
}
#endif

static void *run(void *arg) {
  job *j = arg;
  for (int m = 0; m < NMODES; m++)
  SAMPLE32_FOR(i, j->lo, j->hi) {
    uint32_t w = (uint32_t)i;
    float x = f_of(w);
    int qnan = isnan(x) && (w & 0x400000u);
    if (isnan(x) && !qnan) continue; /* signaling NaN */
    if (M && !(fabsf(x) <= (float)M)) continue;
#ifdef MATHRI_TEST_DIR
    if (m) fesetround(modes[m]);
#endif
    FL_CLEAR();
    float y = FN(x);
    int fl = FL_TEST();
#ifdef MATHRI_TEST_DIR
    if (m) fesetround(FE_TONEAREST);
#endif
    if (qnan) {
      if (fl & (F_INV | F_DZ | F_OF | F_UF)) note(j, NAN_FLAG, w, m);
      continue;
    }
    int inv = isnan(y);
    int dz = !inv && isinf(y) && !isinf(x) && pole(x);
#ifdef MATHRI_TEST_DIR
    int of = !inv && !isinf(x) && !pole(x) &&
             (isinf(y) || (fabsf(y) == FLT_MAX && overflows(x, m)));
#else
    int of = !inv && isinf(y) && !isinf(x) && !pole(x);
#endif
    if (inv && !(fl & F_INV)) note(j, MISS_INV, w, m);
    if (dz && !(fl & F_DZ)) note(j, MISS_DZ, w, m);
    if (of && !(fl & F_OF)) note(j, MISS_OF, w, m);
    if (!inv && (fl & F_INV)) note(j, SPUR_INV, w, m);
    if (!dz && (fl & F_DZ)) note(j, SPUR_DZ, w, m);
    if (!of && (fl & F_OF)) note(j, SPUR_OF, w, m);
    float rn;
    int side;
    if (!(fl & F_UF) && !inv && fabsf(y) < 0x1p-126f && reftab_get(&tab, x, &rn, &side) &&
        side != 0)
      note(j, MISS_UF, w, m);
  }
  return NULL;
}

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 1;
  reftab_load(&tab, REFTAB);
  sample32_init(1ull << 32, sample32_word);
  static job jobs[POOL_JOBS];
  for (int i = 0; i < POOL_JOBS; i++) {
    jobs[i].lo = (1ull << 32) * (uint64_t)i / POOL_JOBS;
    jobs[i].hi = (1ull << 32) * (uint64_t)(i + 1) / POOL_JOBS;
  }
  pool_run(jobs, sizeof jobs[0], POOL_JOBS, T, run);
  int bad = 0;
  printf("%s:", STR(FN));
  for (int k = 0; k < NKIND; k++) {
    uint64_t n = 0;
    uint32_t first = 0;
    int fm = 0;
    for (int i = 0; i < POOL_JOBS; i++)
      if (jobs[i].n[k]) {
        if (!n) { first = jobs[i].first[k]; fm = jobs[i].first_mode[k]; }
        n += jobs[i].n[k];
      }
    if (!n) continue;
    static const char *const mode_name[4] = {"RN", "RD", "RU", "RZ"};
    printf(" %llu %s (first %08x, %a, in %s);", (unsigned long long)n, kind_name[k], first,
           (double)f_of(first), mode_name[fm]);
    bad = 1;
  }
  printf(bad ? "\n" : " ok\n");
  return bad;
}
