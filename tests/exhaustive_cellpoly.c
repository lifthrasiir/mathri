/* Exhaustive check of a program printed by tools/cellpoly (mathri-cellpoly FUNC --out FILE.c): on every one
 * of the 2^32 words, FN(x) called in round-to-nearest, round-down, round-up and round-toward-zero
 * (the hardware's modes, set by fesetround) against f(x) rounded in that mode, bit for bit, from the
 * reference table (tests/reftab.h); NaN must give NaN. The words outside the table (±inf, NaN)
 * take the values of -DINF_POS, -DINF_NEG (the results at +inf and -inf). The zeros and poles of
 * sinpi, cospi and tanpi (-DMATHRI_TEST_TANPI, ...) are the IEEE words of tests/pif_ieee.h.
 *
 * Unlike the generator, which emulates the four modes in round-to-nearest, this runs the C as
 * compiled, so it also checks the printer and the compiler (-frounding-math -ffp-contract=off).
 *
 *     cc -O2 -std=c99 -frounding-math -ffp-contract=off -Itests -DFN=mathri_cellpoly_exp2f \
 *        -DINF_POS=INFINITY -DINF_NEG=0.0f -DREFTAB=\"exp2f\" -DPROTO=\"../tools/cellpoly/generated/exp2f.c\" \
 *        tests/exhaustive_cellpoly.c -lm -lpthread -o exhaustive_cellpoly
 *     MATHRI_REFTAB=build/reftab exhaustive_cellpoly [THREADS] [BENCH]
 *
 * With a second argument it also times FN in each mode (throughput, ns per call, x in [0, 16));
 * THREADS = 0 only times it.
 */
#define _POSIX_C_SOURCE 199309L
#include <fenv.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "pif_ieee.h"
#include "reftab.h"
#include PROTO

#if !defined(FN) || !defined(REFTAB) || !defined(INF_POS) || !defined(INF_NEG)
#error "build with -DFN, -DREFTAB, -DINF_POS and -DINF_NEG (see the header)"
#endif

static reftab tab;

static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *const mode_names[4] = {"RN", "RD", "RU", "RZ"};

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

/* f(x) rounded in mode m (index into modes), from the table. */
static float want_of(float x, int m) {
  if (isnan(x)) return x;
  if (isinf(x)) return x > 0 ? INF_POS : INF_NEG;
#ifdef PIF_KIND
  int64_t sw = pif_special(PIF_KIND, x);
  if (sw >= 0) return f_of((uint32_t)sw);
#endif
  float rn, rd, ru;
  int side;
  if (!reftab_get(&tab, x, &rn, &side)) {
    fprintf(stderr, "%08x is not in the table\n", u_of(x));
    exit(2);
  }
  reftab_dir(rn, side, &rd, &ru);
  switch (m) {
  case 0: return rn;
  case 1: return rd;
  case 2: return ru;
  default: return signbit(rd) ? ru : rd;
  }
}

typedef struct {
  uint64_t lo, hi, wrong[4], lost;
  uint32_t first[4];
} job;

/* The mode is set once for a block of words: setting it costs more than FN. */
enum { BLOCK = 4096 };

static void *run(void *arg) {
  job *j = arg;
  float y[BLOCK];
  for (int m = 0; m < 4; m++) {
    for (uint64_t k = j->lo; k < j->hi; k += BLOCK) {
      int n = j->hi - k < BLOCK ? (int)(j->hi - k) : BLOCK;
      fesetround(modes[m]);
      for (int i = 0; i < n; i++) y[i] = FN(f_of((uint32_t)k + (uint32_t)i));
      if (fegetround() != modes[m]) j->lost++;
      fesetround(FE_TONEAREST);
      for (int i = 0; i < n; i++) {
        float w = want_of(f_of((uint32_t)k + (uint32_t)i), m);
        int ok = isnan(w) ? isnan(y[i]) : u_of(y[i]) == u_of(w);
        if (!ok && j->wrong[m]++ == 0) j->first[m] = (uint32_t)k + (uint32_t)i;
      }
    }
  }
  return NULL;
}

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + 1e-9 * t.tv_nsec;
}

/* Throughput in mode m over the words of [lo, lo + n): ns per call. */
static double bench(int m, uint32_t lo, uint32_t n) {
  volatile float sink = 0;
  float acc = 0;
  fesetround(modes[m]);
  double t0 = now();
  for (uint32_t i = 0; i < n; i++) acc += FN(f_of(lo + (i * 2654435761u) % n));
  double t1 = now();
  fesetround(FE_TONEAREST);
  sink = acc;
  (void)sink;
  return (t1 - t0) / n * 1e9;
}

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 16;
  if (T < 1) {
    for (int m = 0; m < 4; m++)
      printf("%s: %.2f ns/call (x in [0, 16))\n", mode_names[m], bench(m, 0, 0x41800000u));
    return 0;
  }
  reftab_load(&tab, REFTAB);
  job *jobs = calloc((size_t)T, sizeof *jobs);
  pthread_t *th = calloc((size_t)T, sizeof *th);
  uint64_t N = 1ull << 32;
  for (int t = 0; t < T; t++) {
    jobs[t].lo = N * t / T;
    jobs[t].hi = N * (t + 1) / T;
    pthread_create(&th[t], NULL, run, &jobs[t]);
  }
  uint64_t wrong[4] = {0}, lost = 0;
  uint32_t first[4] = {0};
  for (int t = 0; t < T; t++) {
    pthread_join(th[t], NULL);
    lost += jobs[t].lost;
    for (int m = 0; m < 4; m++) {
      if (jobs[t].wrong[m] && !wrong[m]) first[m] = jobs[t].first[m];
      wrong[m] += jobs[t].wrong[m];
    }
  }
  int bad = lost != 0;
  for (int m = 0; m < 4; m++) {
    printf("%s: %llu wrong", mode_names[m], (unsigned long long)wrong[m]);
    if (wrong[m]) printf(" (first %08x)", first[m]);
    printf("\n");
    bad |= wrong[m] != 0;
  }
  if (lost) printf("the mode was lost on %llu calls\n", (unsigned long long)lost);
  if (argc > 2) {
    for (int m = 0; m < 4; m++)
      printf("%s: %.2f ns/call (x in [0, 16))\n", mode_names[m], bench(m, 0, 0x41800000u));
  }
  return bad;
}
