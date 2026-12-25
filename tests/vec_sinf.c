/* The SPMD function FN_xL (L = LANES, default 4) against the scalar FN, bit for bit, on every
 * binary32 word.  Lane l of a call takes w + l * 2^32/L for w < 2^32/L, so every word is a lane of
 * exactly one call, and the lanes of a call mostly take different branches (exponents and signs
 * differ).  A second pass gives the L lanes neighbouring words (the branches agree).
 *
 * Sampled (WORDS given): instead of every word, the words of the file WORDS (one token each: a 32-bit
 * word, or a C float literal for its bits; check_c.py lists the function's constants), each also
 * plus and minus 1 and negated, the special words, and NRANDOM random words.  Each is checked as a
 * lane among neighbouring words (the aligned block of L words around it) and as a lane among random
 * words.
 *
 * Usage: vec_sinf THREADS [WORDS NRANDOM]   Build: see tools/check_c.py (-DFN=name [-DLANES=L];
 * -DMATHRI_TEST_IN for an interval version, both ends compared).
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

/* whether lane l of the vector result y differs from the scalar function on x */
#ifdef MATHRI_TEST_IN
typedef CAT(VT, _in) VR;
static int differ(const VR *y, int l, float x) {
  mathri_f32_in s = FN(x);
  return bits(y->lo[l]) != bits(s.lo) || bits(y->hi[l]) != bits(s.hi);
}
#else
typedef VT VR;
static int differ(const VR *y, int l, float x) { return bits((*y)[l]) != bits(FN(x)); }
#endif

static void *run(void *arg) {
  job *j = arg;
  for (uint32_t w = j->lo; w < j->hi; w++) {
    uint32_t in[LANES];
    VT x = {0};
    for (int l = 0; l < LANES; l++) {
      in[l] = j->spread ? w + (uint32_t)l * SPAN : w * LANES + (uint32_t)l;
      x[l] = flt(in[l]);
    }
    VR y = FNV(x);
    for (int l = 0; l < LANES; l++)
      if (differ(&y, l, flt(in[l]))) {
        if (j->bad++ == 0) j->first_bad = in[l];
      }
  }
  return NULL;
}

/* Sampled: the words ws[lo, hi). */
typedef struct {
  const uint32_t *ws;
  size_t lo, hi;
  uint64_t seed, n, bad;
  uint32_t first_bad;
} sjob;

static uint32_t rnd(uint64_t *s) {
  *s = *s * 6364136223846793005ull + 1442695040888963407ull;
  return (uint32_t)(*s >> 32);
}

static void check(sjob *j, const uint32_t *in) {
  VT x;
  for (int l = 0; l < LANES; l++) x[l] = flt(in[l]);
  VR y = FNV(x);
  for (int l = 0; l < LANES; l++) {
    j->n++;
    if (differ(&y, l, flt(in[l]))) {
      if (j->bad++ == 0) j->first_bad = in[l];
    }
  }
}

static void *srun(void *arg) {
  sjob *j = arg;
  for (size_t i = j->lo; i < j->hi; i++) {
    uint32_t w = j->ws[i], in[LANES];
    for (int l = 0; l < LANES; l++) in[l] = w - w % LANES + (uint32_t)l;
    check(j, in);
    for (int l = 0; l < LANES; l++) in[l] = l == (int)(w % LANES) ? w : rnd(&j->seed);
    check(j, in);
  }
  return NULL;
}

static int sampled(int nt, const char *path, unsigned long nrandom) {
  FILE *f = fopen(path, "r");
  if (!f) { perror(path); return 2; }
  static const uint32_t specials[] = {0x00000000, 0x00000001, 0x007fffff, 0x00800000, 0x3f800000,
    0x7f7fffff, 0x7f800000, 0x7f800001, 0x7fc00000, 0x7fffffff};
  size_t n = 0, cap = 1024;
  uint32_t *ws = malloc(cap * sizeof *ws);
#define PUSH(v) do { if (n == cap) ws = realloc(ws, (cap *= 2) * sizeof *ws); ws[n++] = (v); } while (0)
  char tok[256];
  while (fscanf(f, "%255s", tok) == 1) {
    size_t k = strlen(tok);
    while (k && (tok[k - 1] == 'u' || tok[k - 1] == 'U' || tok[k - 1] == 'f' || tok[k - 1] == 'F'))
      tok[--k] = 0;
    uint32_t w = strchr(tok, '.') || strchr(tok, 'p') ? bits(strtof(tok, NULL))
                                                       : (uint32_t)strtoul(tok, NULL, 0);
    for (uint32_t sgn = 0; sgn < 2; sgn++) {
      uint32_t v = w ^ (sgn << 31);
      PUSH(v - 1); PUSH(v); PUSH(v + 1);
    }
  }
  fclose(f);
  for (size_t i = 0; i < sizeof specials / sizeof specials[0]; i++) {
    PUSH(specials[i]); PUSH(specials[i] | 0x80000000u);
  }
  uint64_t s = 0x9e3779b97f4a7c15ull;
  for (unsigned long i = 0; i < nrandom; i++) PUSH(rnd(&s));
#undef PUSH
  pthread_t *t = malloc(sizeof *t * (size_t)nt);
  sjob *js = calloc((size_t)nt, sizeof *js);
  for (int i = 0; i < nt; i++) {
    js[i].ws = ws;
    js[i].lo = n * (size_t)i / (size_t)nt;
    js[i].hi = n * (size_t)(i + 1) / (size_t)nt;
    js[i].seed = 0x2545f4914f6cdd1dull * (uint64_t)(i + 1);
    pthread_create(&t[i], NULL, srun, &js[i]);
  }
  uint64_t tot = 0, bad = 0;
  for (int i = 0; i < nt; i++) {
    pthread_join(t[i], NULL);
    if (js[i].bad && !bad) printf("first mismatch at word %08x\n", js[i].first_bad);
    bad += js[i].bad;
    tot += js[i].n;
  }
  printf("%s_x%d: %llu of %llu sampled lanes differ from %s\n", STR(FN), LANES,
         (unsigned long long)bad, (unsigned long long)tot, STR(FN));
  free(ws);
  free(t);
  free(js);
  return bad != 0;
}

int main(int argc, char **argv) {
  int nt = argc > 1 ? atoi(argv[1]) : 1;
  if (nt < 1) nt = 1;
  if (argc > 3) return sampled(nt, argv[2], strtoul(argv[3], NULL, 10));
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
