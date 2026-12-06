/* The SPMD function FN_x4 against the scalar FN, bit for bit, on every binary32 word.  The four
 * lanes of a call take w, w + 2^30, w + 2^31 and w + 3*2^30 for w < 2^30, so every word is a lane
 * of exactly one call, and the lanes of a call mostly take different branches (exponents and signs
 * differ).  A second pass gives the four lanes neighbouring words (the branches agree).
 *
 * Usage: vec_sinf THREADS   Build: see tools/check_c.sh (-DFN=name).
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
#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define FNV CAT(FN, _x4)
#define STR2(x) #x
#define STR(x) STR2(x)

typedef struct {
  uint32_t lo, hi; /* w in [lo, hi) */
  int spread;
  uint64_t bad;
  uint32_t first_bad;
} job;

static uint32_t bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float flt(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static void *run(void *arg) {
  job *j = arg;
  for (uint32_t w = j->lo; w < j->hi; w++) {
    uint32_t in[4];
    for (int l = 0; l < 4; l++)
      in[l] = j->spread ? w + (uint32_t)l * 0x40000000u : (w << 2) + (uint32_t)l;
    mathri_f32x4 x = {flt(in[0]), flt(in[1]), flt(in[2]), flt(in[3])};
    mathri_f32x4 y = FNV(x);
    for (int l = 0; l < 4; l++)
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
      js[i].lo = (uint32_t)((uint64_t)0x40000000u * (uint64_t)i / (uint64_t)nt);
      js[i].hi = (uint32_t)((uint64_t)0x40000000u * (uint64_t)(i + 1) / (uint64_t)nt);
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
  printf("%s_x4: %llu of 2 x 2^32 lanes differ from %s\n", STR(FN), (unsigned long long)bad, STR(FN));
  return bad != 0;
}
