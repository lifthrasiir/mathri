/* Throughput of a generated sin against libm sinf: N inputs uniform in [-R, R], R rounds. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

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
  const float ranges[] = {0x1.921fb6p0f, 256.0f};
  for (unsigned k = 0; k < 2; k++) {
    float R = ranges[k];
    srand(1);
    for (int i = 0; i < N; i++) in[i] = R * (2.0f * rand() / (float)RAND_MAX - 1.0f);
    printf("|x| <= %g:\n", R);
    BENCH("libm sinf", sinf);
    BENCH("mathri_sinf_p3", mathri_sinf_p3);
  }
  return 0;
}
