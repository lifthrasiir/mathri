/* The SPMD function FN_x2 against the scalar FN, bit for bit.  Random pairs of lanes drawn from
 * different classes (any word; |x| in [2^-30, 2^40); |x| >= 2^500; tiny), so the lanes of a call
 * mostly take different branches; then, with a file of hard-to-round inputs (CORE-MATH's sin.wc
 * format: one double per line, `#` comments) on stdin, each of them in either lane next to a random
 * word, and in both lanes with its negation, so the rare accurate path runs in one lane or both.
 *
 * Usage: vec_sin64 N THREADS [< sin.wc]   Build: see tools/check_c64.sh (-DFN=name).
 */
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "mathri.h"

#ifndef FN
#error "build with -DFN=<function name>"
#endif
#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define FNV CAT(FN, _x2)
#define STR2(x) #x
#define STR(x) STR2(x)

static double d_of(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }
static uint64_t u_of(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }

static uint64_t next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

static double rand_exp(uint64_t *s, int lo, int hi) {
  uint64_t r = next(s);
  uint64_t e = (uint64_t)(lo + (int)(next(s) % (uint64_t)(hi - lo + 1)) + 1023);
  return d_of((r & 0x800fffffffffffffu) | (e << 52));
}

static double rand_class(uint64_t *s) {
  switch (next(s) % 4) {
  case 0: return d_of(next(s));
  case 1: return rand_exp(s, -30, 39);
  case 2: return rand_exp(s, 500, 1023);
  default: return rand_exp(s, -1022, -27);
  }
}

static double *hard;
static size_t nhard;

typedef struct {
  uint64_t seed, n, count, bad;
  size_t hlo, hhi;
  double first_bad;
} job;

static void check(job *j, double a, double b) {
  mathri_f64x2 y = FNV((mathri_f64x2){a, b});
  j->count += 2;
  if (u_of(y[0]) != u_of(FN(a)) && j->bad++ == 0) j->first_bad = a;
  if (u_of(y[1]) != u_of(FN(b)) && j->bad++ == 0) j->first_bad = b;
}

static void *run(void *arg) {
  job *j = arg;
  uint64_t s = j->seed;
  for (uint64_t i = 0; i < j->n; i++) check(j, rand_class(&s), rand_class(&s));
  for (size_t i = j->hlo; i < j->hhi; i++) {
    check(j, hard[i], rand_class(&s));
    check(j, rand_class(&s), hard[i]);
    check(j, hard[i], -hard[i]);
  }
  return NULL;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], NULL, 10) : 100000;
  int nt = argc > 2 ? atoi(argv[2]) : 1;
  if (nt < 1) nt = 1;
  if (!isatty(0)) {
    size_t cap = 1 << 16;
    hard = malloc(cap * sizeof *hard);
    char line[256];
    while (fgets(line, sizeof line, stdin)) {
      char *h = strchr(line, '#');
      if (h) *h = 0;
      char *end;
      double x = strtod(line, &end);
      if (end == line || !isfinite(x)) continue;
      if (nhard == cap) hard = realloc(hard, (cap *= 2) * sizeof *hard);
      hard[nhard++] = x;
    }
  }
  pthread_t *t = malloc(sizeof *t * (size_t)nt);
  job *js = calloc((size_t)nt, sizeof *js);
  for (int i = 0; i < nt; i++) {
    js[i].seed = 0x5eed0000u + (uint64_t)i;
    js[i].n = n;
    js[i].hlo = nhard * (size_t)i / (size_t)nt;
    js[i].hhi = nhard * (size_t)(i + 1) / (size_t)nt;
    pthread_create(&t[i], NULL, run, &js[i]);
  }
  uint64_t count = 0, bad = 0;
  for (int i = 0; i < nt; i++) {
    pthread_join(t[i], NULL);
    if (js[i].bad && !bad) printf("first mismatch at %a\n", js[i].first_bad);
    count += js[i].count;
    bad += js[i].bad;
  }
  printf("%s_x2: %llu of %llu lanes differ from %s (%zu hard inputs)\n", STR(FN),
         (unsigned long long)bad, (unsigned long long)count, STR(FN), nhard);
  return bad != 0;
}
