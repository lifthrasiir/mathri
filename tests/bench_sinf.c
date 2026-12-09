/* Throughput of generated sins against libm sinf: N inputs uniform in [-R, R], or with a random
 * exponent in [Elo, Ehi] for the large ranges. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define MATHRI_IMPLS 1 /* the programs under their own names, work versions included */
#include "mathri.h"

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + 1e-9 * t.tv_nsec;
}

#define N (1 << 16)
static float in[N], out[N];

#define BENCH(label, f)                                                                 \
  do {                                                                                  \
    double best = 1e9;                                                                  \
    for (int rep = 0; rep < 20; rep++) {                                                \
      double t0 = now();                                                                \
      for (int r = 0; r < 50; r++)                                                      \
        for (int i = 0; i < N; i++) out[i] = f(in[i]);                                  \
      double t = (now() - t0) / (50.0 * N);                                             \
      if (t < best) best = t;                                                           \
    }                                                                                   \
    float acc = 0;                                                                      \
    for (int i = 0; i < N; i++) acc += out[i];                                          \
    printf("  %-16s %6.3f ns/call   (checksum %g)\n", label, best * 1e9, acc);         \
  } while (0)

int main(void) {
  const float ranges[] = {0x1.921fb6p0f, 256.0f, 32768.0f};
  for (unsigned k = 0; k < 3; k++) {
    float R = ranges[k];
    srand(1);
    for (int i = 0; i < N; i++) in[i] = R * (2.0f * rand() / (float)RAND_MAX - 1.0f);
    printf("|x| <= %g:\n", R);
    BENCH("libm sinf", sinf);
    if (R <= 256) BENCH("p3_m256", mathri_impl_sinf_p3_m256);
    BENCH("p3_m32768", mathri_impl_sinf_p3_m32768);
    BENCH("p3", mathri_impl_sinf_p3);
    BENCH("p3_cut256", mathri_impl_sinf_p3_cut256);
    BENCH("p3_cut4", mathri_impl_sinf_p3_cut4);
  }
  const int bands[][2] = {{15, 20}, {20, 60}, {60, 127}};
  for (unsigned k = 0; k < 3; k++) {
    srand(1);
    for (int i = 0; i < N; i++) {
      int e = bands[k][0] + rand() % (bands[k][1] - bands[k][0]);
      float m = 1.0f + rand() / (float)RAND_MAX;
      in[i] = ldexpf(rand() & 1 ? -m : m, e);
    }
    printf("|x| in [2^%d, 2^%d):\n", bands[k][0], bands[k][1]);
    BENCH("libm sinf", sinf);
    BENCH("p3", mathri_impl_sinf_p3);
    BENCH("p3_cut4", mathri_impl_sinf_p3_cut4);
  }
  return 0;
}
