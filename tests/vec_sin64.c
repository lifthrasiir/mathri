/* The SPMD function FN_xL (L = LANES, default 2) against the scalar FN, bit for bit.  Random
 * lanes drawn from different classes (any word; |x| in [2^-30, 2^40); |x| >= 2^500; tiny), so the
 * lanes of a call mostly take different branches; then, with a file of hard-to-round inputs
 * (CORE-MATH's sin.wc format: one double per line, `#` comments) on stdin, each of them in one lane
 * among random words (each lane in turn), and in every lane (with alternating signs), so the rare
 * accurate path runs in one lane or all.
 *
 * With -DMATHRI_TEST_IN, FN is an interval version: both ends compared.
 *
 * N calls on random words and the hard inputs are split into a fixed set of jobs, whatever THREADS.
 *
 * Usage: vec_sin64 N THREADS [< sin.wc]   Build: see tools/check_c64.py (-DFN=name [-DLANES=L]).
 */
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "mathri.h"
#include "pool.h"

#ifndef FN
#error "build with -DFN=<function name>"
#endif
#ifndef LANES
#define LANES 2
#endif
#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define FNV CAT(FN, CAT(_x, LANES))
#define VT CAT(mathri_f64x, LANES)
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

static void check(job *j, const double *in) {
  VT x;
  for (int l = 0; l < LANES; l++) x[l] = in[l];
  j->count += LANES;
#ifdef MATHRI_TEST_IN
  CAT(VT, _in) y = FNV(x);
  for (int l = 0; l < LANES; l++) {
    mathri_f64_in r = FN(in[l]);
    if ((u_of(y.lo[l]) != u_of(r.lo) || u_of(y.hi[l]) != u_of(r.hi)) && j->bad++ == 0) j->first_bad = in[l];
  }
#else
  VT y = FNV(x);
  for (int l = 0; l < LANES; l++)
    if (u_of(y[l]) != u_of(FN(in[l])) && j->bad++ == 0) j->first_bad = in[l];
#endif
}

static void *run(void *arg) {
  job *j = arg;
  uint64_t s = j->seed;
  double in[LANES];
  for (uint64_t i = 0; i < j->n; i++) {
    for (int l = 0; l < LANES; l++) in[l] = rand_class(&s);
    check(j, in);
  }
  for (size_t i = j->hlo; i < j->hhi; i++) {
    for (int k = 0; k < LANES; k++) {
      for (int l = 0; l < LANES; l++) in[l] = l == k ? hard[i] : rand_class(&s);
      check(j, in);
    }
    for (int l = 0; l < LANES; l++) in[l] = l % 2 ? -hard[i] : hard[i];
    check(j, in);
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
  job *js = calloc(POOL_JOBS, sizeof *js);
  for (int i = 0; i < POOL_JOBS; i++) {
    js[i].seed = 0x5eed0000u + (uint64_t)i;
    js[i].n = pool_share(n, i, POOL_JOBS);
    js[i].hlo = nhard * (size_t)i / POOL_JOBS;
    js[i].hhi = nhard * (size_t)(i + 1) / POOL_JOBS;
  }
  pool_run(js, sizeof *js, POOL_JOBS, nt, run);
  uint64_t count = 0, bad = 0;
  for (int i = 0; i < POOL_JOBS; i++) {
    if (js[i].bad && !bad) printf("first mismatch at %a\n", js[i].first_bad);
    count += js[i].count;
    bad += js[i].bad;
  }
  printf("%s_x%d: %llu of %llu lanes differ from %s (%zu hard inputs)\n", STR(FN), LANES,
         (unsigned long long)bad, (unsigned long long)count, STR(FN), nhard);
  return bad != 0;
}
