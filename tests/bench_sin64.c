/* Throughput and latency of a binary64 sin (FN) against libm sin.  Throughput: independent calls
 * over N inputs; latency: each input depends on the previous result.  Build with -DFN=name: a
 * public name, or with -DMATHRI_IMPLS=1 a program's own (mathri_impl_sin_cr_acc). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#include "mathri.h"

#define STR2(x) #x
#define STR(x) STR2(x)

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + 1e-9 * t.tv_nsec;
}

#define N (1 << 16)
static double in[N], out[N];

#define BENCH(label, f)                                                                     \
  do {                                                                                      \
    double tp = 1e9, lat = 1e9;                                                             \
    for (int rep = 0; rep < 15; rep++) {                                                    \
      double t0 = now();                                                                    \
      for (int r = 0; r < 20; r++)                                                          \
        for (int i = 0; i < N; i++) out[i] = f(in[i]);                                      \
      double t = (now() - t0) / (20.0 * N);                                                 \
      if (t < tp) tp = t;                                                                   \
      double y = 0;                                                                         \
      t0 = now();                                                                           \
      for (int r = 0; r < 20; r++)                                                          \
        for (int i = 0; i < N; i++) y = f(in[i] + y * 0x1p-200);                            \
      t = (now() - t0) / (20.0 * N);                                                        \
      if (t < lat) lat = t;                                                                 \
      out[0] += y;                                                                          \
    }                                                                                       \
    double acc = 0;                                                                         \
    for (int i = 0; i < N; i++) acc += out[i];                                              \
    printf("  %-16s %6.3f ns/call  latency %6.3f ns   (checksum %g)\n", label, tp * 1e9,  \
           lat * 1e9, acc);                                                                 \
  } while (0)

static double urand(void) { return rand() / (double)RAND_MAX; }

int main(void) {
  const double ranges[] = {0x1.921fb54442d18p1, 1e3, 1e6};
  for (unsigned k = 0; k < 3; k++) {
    double R = ranges[k];
    srand(1);
    for (int i = 0; i < N; i++) in[i] = R * (2.0 * urand() - 1.0);
    printf("|x| <= %g:\n", R);
    BENCH("libm sin", sin);
    BENCH(STR(FN), FN);
  }
  const int bands[][2] = {{20, 30}, {30, 60}, {60, 1023}, {-30, 1023}};
  for (unsigned k = 0; k < 4; k++) {
    srand(1);
    for (int i = 0; i < N; i++) {
      int e = bands[k][0] + rand() % (bands[k][1] - bands[k][0]);
      double m = 1.0 + urand();
      in[i] = ldexp(rand() & 1 ? -m : m, e);
    }
    printf("|x| in [2^%d, 2^%d):\n", bands[k][0], bands[k][1]);
    BENCH("libm sin", sin);
    BENCH(STR(FN), FN);
  }
  return 0;
}
