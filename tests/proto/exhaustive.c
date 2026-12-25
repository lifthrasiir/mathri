/* Exhaustive check of a prototype: FN(x) on all 2^32 words in the four rounding modes against the
 * reference table (tests/reftab.h), bit for bit; NaN must give NaN. An input outside the table (the
 * infinities, NaN, the arguments outside the domain, whose results are constants) is compared with
 * OLD(x), the program of the library. tests/proto/run_log32.sh builds and runs it. */
#include <fenv.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

#include "reftab.h"
#include PROTO
float OLD(float);

enum { B = 1 << 16 };
static reftab tab;
static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *const names[4] = {"RN", "RD", "RU", "RZ"};
static uint32_t next;
static uint64_t wrong[4];
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static void *run(void *arg) {
  (void)arg;
  static __thread float y[4][B];
  uint64_t bad[4] = {0};
  for (;;) {
    uint32_t b = __atomic_fetch_add(&next, 1, __ATOMIC_RELAXED);
    if (b >= 1u << 16) break;
    for (int m = 0; m < 4; m++) {
      fesetround(modes[m]);
      for (uint32_t i = 0; i < B; i++) y[m][i] = FN(f_of(b << 16 | i));
    }
    fesetround(FE_TONEAREST);
    for (uint32_t i = 0; i < B; i++) {
      float x = f_of(b << 16 | i), w[4];
      int side;
      if (isnan(x) || isinf(x) || !reftab_get(&tab, x, &w[0], &side)) w[0] = w[1] = w[2] = w[3] = OLD(x);
      else {
        reftab_dir(w[0], side, &w[1], &w[2]);
        w[3] = signbit(w[1]) ? w[2] : w[1];
      }
      for (int m = 0; m < 4; m++) {
        float v = y[m][i];
        if (isnan(w[m]) ? isnan(v) : u_of(v) == u_of(w[m])) continue;
        if (!bad[m]++) printf("%s %08x: %a, want %a\n", names[m], b << 16 | i, v, w[m]);
      }
    }
  }
  pthread_mutex_lock(&mu);
  for (int m = 0; m < 4; m++) wrong[m] += bad[m];
  pthread_mutex_unlock(&mu);
  return 0;
}

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 4;
  if (T < 1 || T > 256) return 2;
  pthread_t th[256];
  reftab_load(&tab, REFTAB);
  for (int t = 0; t < T; t++) pthread_create(&th[t], 0, run, 0);
  for (int t = 0; t < T; t++) pthread_join(th[t], 0);
  for (int m = 0; m < 4; m++) printf("%s: %llu wrong\n", names[m], (unsigned long long)wrong[m]);
  return (wrong[0] | wrong[1] | wrong[2] | wrong[3]) != 0;
}
