/* Throughput and latency of the correctly rounded sin against libm sinf and, when built with
 * -DWITH_REF and linked with a reference `cr_sinf`, against it.  Throughput: independent calls over
 * N inputs; latency: each input depends on the previous result. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define MATHRI_IMPLS 1 /* the programs under their own names */
#include "mathri.h"

#ifdef WITH_REF
float cr_sinf(float x);
#endif

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + 1e-9 * t.tv_nsec;
}

#define N (1 << 16)
static float in[N], out[N];

#define BENCH(label, f)                                                                     \
  do {                                                                                      \
    double tp = 1e9, lat = 1e9;                                                             \
    for (int rep = 0; rep < 15; rep++) {                                                    \
      double t0 = now();                                                                    \
      for (int r = 0; r < 20; r++)                                                          \
        for (int i = 0; i < N; i++) out[i] = f(in[i]);                                      \
      double t = (now() - t0) / (20.0 * N);                                                 \
      if (t < tp) tp = t;                                                                   \
      float y = 0;                                                                          \
      t0 = now();                                                                           \
      for (int r = 0; r < 20; r++)                                                          \
        for (int i = 0; i < N; i++) y = f(in[i] + y * 0x1p-60f);                            \
      t = (now() - t0) / (20.0 * N);                                                        \
      if (t < lat) lat = t;                                                                 \
      out[0] += y;                                                                          \
    }                                                                                       \
    float acc = 0;                                                                          \
    for (int i = 0; i < N; i++) acc += out[i];                                              \
    printf("  %-12s %6.3f ns/call  latency %6.3f ns   (checksum %g)\n", label, tp * 1e9,      \
           lat * 1e9, acc);                                                                 \
  } while (0)

#ifdef WITH_REF
#define REF BENCH("cr_sinf", cr_sinf)
#else
#define REF
#endif

int main(void) {
  const float ranges[] = {0x1.921fb6p0f, 256.0f, 32768.0f};
  for (unsigned k = 0; k < 3; k++) {
    float R = ranges[k];
    srand(1);
    for (int i = 0; i < N; i++) in[i] = R * (2.0f * rand() / (float)RAND_MAX - 1.0f);
    printf("|x| <= %g:\n", R);
    BENCH("libm sinf", sinf);
    REF;
    BENCH("mathri cr", mathri_impl_sinf_cr);
  }
  const int bands[][2] = {{15, 20}, {20, 60}, {60, 127}, {-5, 127}};
  for (unsigned k = 0; k < 4; k++) {
    srand(1);
    for (int i = 0; i < N; i++) {
      int e = bands[k][0] + rand() % (bands[k][1] - bands[k][0]);
      float m = 1.0f + rand() / (float)RAND_MAX;
      in[i] = ldexpf(rand() & 1 ? -m : m, e);
    }
    printf("|x| in [2^%d, 2^%d):\n", bands[k][0], bands[k][1]);
    BENCH("libm sinf", sinf);
    REF;
    BENCH("mathri cr", mathri_impl_sinf_cr);
  }
  return 0;
}
