/* The floating-point exception flags of a binary32 function FN on every input word, against C's
 * Annex F (F.10): no flag but inexact on a quiet NaN; invalid exactly where a non-NaN input gives a
 * NaN; divide-by-zero exactly at a pole (POLE, below), overflow exactly where a finite input
 * gives an infinity elsewhere; neither, nor invalid, anywhere else.  Inexact is not checked (F.10
 * leaves it unspecified), and neither is a signaling NaN input (unspecified without
 * FE_SNANS_ALWAYS_SIGNAL).  Underflow is required where the result is below 2^-126 and inexact
 * (the reference table REFTAB tells it, tests/reftab.h), and allowed anywhere else (an
 * undeserved underflow, which F.10 leaves unspecified).
 *
 * POLE: 0 none, 1 at +-0 (log), 2 at +-1 (atanh), 3 at the odd multiples of 1/2 (tanpi).
 * M: the words with |x| <= M only (a function of a bounded domain), 0 for all.
 *
 * Usage: flags32 THREADS   Build: -DFN=name -DREFTAB=\"func\" [-DPOLE=k] [-DM=bound]
 * (tools/check_c.py).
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
} job;

static void note(job *j, int k, uint32_t w) {
  if (j->n[k]++ == 0) j->first[k] = w;
}

static void *run(void *arg) {
  job *j = arg;
  for (uint64_t i = j->lo; i < j->hi; i++) {
    uint32_t w = (uint32_t)i;
    float x = f_of(w);
    int qnan = isnan(x) && (w & 0x400000u);
    if (isnan(x) && !qnan) continue; /* signaling NaN */
    if (M && !(fabsf(x) <= (float)M)) continue;
    FL_CLEAR();
    float y = FN(x);
    int fl = FL_TEST();
    if (qnan) {
      if (fl & (F_INV | F_DZ | F_OF | F_UF)) note(j, NAN_FLAG, w);
      continue;
    }
    int inv = isnan(y);
    int dz = !inv && isinf(y) && !isinf(x) && pole(x);
    int of = !inv && isinf(y) && !isinf(x) && !pole(x);
    if (inv && !(fl & F_INV)) note(j, MISS_INV, w);
    if (dz && !(fl & F_DZ)) note(j, MISS_DZ, w);
    if (of && !(fl & F_OF)) note(j, MISS_OF, w);
    if (!inv && (fl & F_INV)) note(j, SPUR_INV, w);
    if (!dz && (fl & F_DZ)) note(j, SPUR_DZ, w);
    if (!of && (fl & F_OF)) note(j, SPUR_OF, w);
    float rn;
    int side;
    if (!(fl & F_UF) && !inv && fabsf(y) < 0x1p-126f && reftab_get(&tab, x, &rn, &side) &&
        side != 0)
      note(j, MISS_UF, w);
  }
  return NULL;
}

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 1;
  reftab_load(&tab, REFTAB);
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
    for (int i = 0; i < POOL_JOBS; i++)
      if (jobs[i].n[k]) {
        if (!n) first = jobs[i].first[k];
        n += jobs[i].n[k];
      }
    if (!n) continue;
    printf(" %llu %s (first %08x, %a);", (unsigned long long)n, kind_name[k], first,
           (double)f_of(first));
    bad = 1;
  }
  printf(bad ? "\n" : " ok\n");
  return bad;
}
