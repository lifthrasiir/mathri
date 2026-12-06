/* The SPMD function FN_xL (L = LANES, default 4) against the scalar FN, bit for bit, on every
 * binary32 word.  Lane l of a call takes w + l * 2^32/L for w < 2^32/L, so every word is a lane of
 * exactly one call, and the lanes of a call mostly take different branches (exponents and signs
 * differ).  A second pass gives the L lanes neighbouring words (the branches agree).
 *
 * Usage: vec_sinf THREADS   Build: see tools/check_c.sh (-DFN=name [-DLANES=L]).
 */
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
#define LANES 4
#endif
#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define FNV CAT(FN, CAT(_x, LANES))
#define VT CAT(mathri_f32x, LANES)
#define SPAN ((uint32_t)(0x100000000ull / LANES))
#define STR2(x) #x
#define STR(x) STR2(x)

typedef struct {
  uint32_t lo, hi; /* w in [lo, hi), below SPAN */
  int spread;
  uint64_t bad;
  uint32_t first_bad;
} job;

static uint32_t bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float flt(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static void *run(void *arg) {
  job *j = arg;
  for (uint32_t w = j->lo; w < j->hi; w++) {
    uint32_t in[LANES];
    VT x;
    for (int l = 0; l < LANES; l++) {
      in[l] = j->spread ? w + (uint32_t)l * SPAN : w * LANES + (uint32_t)l;
      x[l] = flt(in[l]);
    }
    VT y = FNV(x);
    for (int l = 0; l < LANES; l++)
      if (bits(y[l]) != bits(FN(flt(in[l])))) {
        if (j->bad++ == 0) j->first_bad = in[l];
      }
  }
  return NULL;
}

int main(int argc, char **argv) {
  int nt = argc > 1 ? atoi(argv[1]) : 1;
  if (nt < 1) nt = 1;
  uint64_t bad = 0;
  for (int spread = 1; spread >= 0; spread--) {
    pthread_t *t = malloc(sizeof *t * (size_t)nt);
    job *js = calloc((size_t)nt, sizeof *js);
    for (int i = 0; i < nt; i++) {
      js[i].lo = (uint32_t)((uint64_t)SPAN * (uint64_t)i / (uint64_t)nt);
      js[i].hi = (uint32_t)((uint64_t)SPAN * (uint64_t)(i + 1) / (uint64_t)nt);
      js[i].spread = spread;
      pthread_create(&t[i], NULL, run, &js[i]);
    }
    for (int i = 0; i < nt; i++) {
      pthread_join(t[i], NULL);
      if (js[i].bad && !bad) printf("first mismatch at word %08x\n", js[i].first_bad);
      bad += js[i].bad;
    }
    free(t);
    free(js);
  }
  printf("%s_x%d: %llu of 2 x 2^32 lanes differ from %s\n", STR(FN), LANES, (unsigned long long)bad,
         STR(FN));
  return bad != 0;
}
