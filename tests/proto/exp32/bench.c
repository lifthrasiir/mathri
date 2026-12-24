/* Latency / throughput of the prototypes of exp32.h, the library's _cr and CORE-MATH, by the method of
 * tests/bench_table.c (|x| <= pi/2, fresh shuffles, the minimum of the repetitions), in ns and, where
 * perf_event_open gives them, core cycles. The cold path of a prototype is the library's _cr.
 * bench.sh builds and runs it. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include "mathri.h"
typedef float (*fn)(float);
#define FS(X) X(expf) X(exp2f) X(exp10f) X(expm1f) X(exp2m1f) X(exp10m1f) X(sinhf) X(coshf) X(tanhf)
#define D(f) float proto_##f(float); float cr_##f(float);
FS(D)
static const struct { const char *n; fn f[3]; } T[] = {
#define R(f) {#f, {cr_##f, mathri_##f##_cr, proto_##f}},
    FS(R)};
#define N (1 << 18)
static float in[N], out[N];
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int fd = -1;
static double cyc(void) { unsigned long long v; return fd >= 0 && read(fd, &v, 8) == 8 ? (double)v : 0; }
static void shuffle(void) {
  static uint64_t s = 0x9e3779b97f4a7c15u;
  for (int i = N - 1; i > 0; i--) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    const int j = (int)(s % (uint64_t)(i + 1));
    const float f = in[i]; in[i] = in[j]; in[j] = f;
  }
}
int main(int c, char **v) {
  struct perf_event_attr a = {.type = PERF_TYPE_HARDWARE, .size = sizeof a, .config = PERF_COUNT_HW_CPU_CYCLES,
                              .exclude_kernel = 1, .exclude_hv = 1};
  fd = (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
  const int reps = c > 1 ? atoi(v[1]) : 15;
  srand(1);
  for (int i = 0; i < N; i++) in[i] = (float)((2.0 * rand() / RAND_MAX - 1) * 1.5707963267948966);
  static const char *const w[3] = {"core-math", "_cr", "proto"};
  printf("%-10s %-10s %8s %8s %8s %8s  (ns lat, ns thr, cycles lat, cycles thr)\n", "", "", "lat", "thr", "lat", "thr");
  volatile float sink = 0;
  for (unsigned k = 0; k < sizeof T / sizeof *T; k++) {
    double b[3][4];
    for (int j = 0; j < 3; j++) for (int q = 0; q < 4; q++) b[j][q] = 1e30;
    for (int r = 0; r < reps; r++)
      for (int j = 0; j < 3; j++) {
        const fn f = T[k].f[j];
        shuffle();
        double c0 = cyc(), t0 = now();
        for (int i = 0; i < N; i++) out[i] = f(in[i]);
        double t1 = now(), c1 = cyc();
        sink += out[r];
        float y = 0;
        double c2 = cyc(), t2 = now();
        for (int i = 0; i < N; i++) y = f(in[i] + y * 0x1p-100f);
        double t3 = now(), c3 = cyc();
        sink += y;
        const double m[4] = {(t3 - t2) / N, (t1 - t0) / N, (c3 - c2) / N, (c1 - c0) / N};
        for (int q = 0; q < 4; q++) if (m[q] < b[j][q]) b[j][q] = m[q];
      }
    for (int j = 0; j < 3; j++)
      printf("%-10s %-10s %8.2f %8.2f %8.1f %8.1f\n", T[k].n, w[j], b[j][0], b[j][1], b[j][2], b[j][3]);
  }
  (void)sink;
  return 0;
}
