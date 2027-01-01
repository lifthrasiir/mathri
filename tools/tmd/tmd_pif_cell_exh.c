/* tools/tmd/tmd_pif_cell_exh.c: exhaustive check of a CellPoly pi-family program in RN, RD, RU, RZ: the reference table off the
 * zeros and poles, the IEEE words (tests/pif_ieee.h) on them, NaN for NaN and infinities.
 * cc -O2 -std=c99 -frounding-math -ffp-contract=off -I tests -DFN=... -DKIND=0 -DREFTAB=\"sinpif\" -DPROTO=\"...\" */
#define _POSIX_C_SOURCE 199309L
#include <fenv.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "reftab.h"
#include "pif_ieee.h"
#include PROTO

static reftab tab;
static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *const mode_names[4] = {"RN", "RD", "RU", "RZ"};
static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static float want_of(float x, int m) {
  if (!isfinite(x)) return NAN;
  int64_t sp = pif_special(KIND, x);
  if (sp >= 0) return f_of((uint32_t)sp);
  float rn, rd, ru; int side;
  if (!reftab_get(&tab, x, &rn, &side)) { fprintf(stderr, "%08x not in table\n", u_of(x)); exit(2); }
  reftab_dir(rn, side, &rd, &ru);
  switch (m) { case 0: return rn; case 1: return rd; case 2: return ru; default: return signbit(rd) ? ru : rd; }
}

typedef struct { uint64_t lo, hi, wrong[4]; uint32_t first[4][4]; } job;

static void *run(void *arg) {
  job *j = arg;
  for (int m = 0; m < 4; m++)
    for (uint64_t k = j->lo; k < j->hi; k++) {
      float x = f_of((uint32_t)k);
      fesetround(modes[m]);
      float y = FN(x);
      fesetround(FE_TONEAREST);
      float w = want_of(x, m);
      int ok = isnan(w) ? isnan(y) : u_of(y) == u_of(w);
      if (!ok) { if (j->wrong[m] < 4) j->first[m][j->wrong[m]] = (uint32_t)k; j->wrong[m]++; }
    }
  return NULL;
}

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 8;
  reftab_load(&tab, REFTAB);
  job *jobs = calloc(T, sizeof *jobs); pthread_t *th = calloc(T, sizeof *th);
  uint64_t N = 1ull << 32;
  for (int t = 0; t < T; t++) { jobs[t].lo = N * t / T; jobs[t].hi = N * (t + 1) / T; pthread_create(&th[t], NULL, run, &jobs[t]); }
  uint64_t wrong[4] = {0};
  for (int t = 0; t < T; t++) {
    pthread_join(th[t], NULL);
    for (int m = 0; m < 4; m++) {
      for (uint64_t i = 0; i < jobs[t].wrong[m] && i < 4 && wrong[m] + i < 8; i++)
        printf("  %s wrong at %08x\n", mode_names[m], jobs[t].first[m][i]);
      wrong[m] += jobs[t].wrong[m];
    }
  }
  int bad = 0;
  for (int m = 0; m < 4; m++) { printf("%s: %llu wrong\n", mode_names[m], (unsigned long long)wrong[m]); bad |= wrong[m] != 0; }
  return bad;
}
