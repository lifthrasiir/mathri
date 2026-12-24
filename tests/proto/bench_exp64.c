/* Latency and throughput of tests/proto/exp64.c, of the present mathri_<f>_cr and of CORE-MATH, in the
 * manner of tests/bench_table.c: 2^18 inputs in |x| <= pi/2 (four shuffled copies of 2^16), shuffled
 * again before each repetition, the latency chained through x + y*2^-200, the minimum over the
 * repetitions. Core cycles where perf_event_open works, else ns times GHZ (-DGHZ=...; the TSC's clock
 * where the frequency is fixed). Usage: bench_exp64 [REPS]   (default 15) */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#include "exp64.c"
#ifndef GHZ
#define GHZ 0
#endif
#define X(f) double cr_##f(double);
X(exp) X(exp2) X(exp10) X(expm1) X(sinh) X(cosh) X(tanh)
#undef X
#define N (1 << 16)
#define NA (4 * N)
static double in[NA], out[NA];
static int fd = -1;
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return 1e9 * t.tv_sec + t.tv_nsec; }
static double cyc(void) {
  unsigned long long v;
  if (fd >= 0 && read(fd, &v, sizeof v) == sizeof v) return (double)v;
  return GHZ ? now() * GHZ : now();
}
static void shuffle(void) {
  static uint64_t s = 0x9e3779b97f4a7c15u;
  for (int i = NA - 1; i > 0; i--) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    int j = (int)(s % (uint64_t)(i + 1));
    double t = in[i]; in[i] = in[j]; in[j] = t;
  }
}
volatile double sink;
/* The calls go through a pointer, as to another translation unit. */
static __attribute__((noinline)) void run(double (*f)(double), int reps, double *lat, double *thr) {
  *lat = *thr = 1e30;
  for (int r = 0; r < reps; r++) {
    shuffle();
    double c0 = cyc();
    for (int i = 0; i < NA; i++) out[i] = f(in[i]);
    double c1 = cyc(), y = 0;
    for (int i = 0; i < NA; i++) y = f(in[i] + y * 0x1p-200);
    double c2 = cyc();
    sink = y + out[r];
    if ((c1 - c0) / NA < *thr) *thr = (c1 - c0) / NA;
    if ((c2 - c1) / NA < *lat) *lat = (c2 - c1) / NA;
  }
}
int main(int argc, char **argv) {
  int reps = argc > 1 ? atoi(argv[1]) : 15;
  struct perf_event_attr a = {.type = PERF_TYPE_HARDWARE, .size = sizeof a, .config = PERF_COUNT_HW_CPU_CYCLES,
                              .exclude_kernel = 1, .exclude_hv = 1};
  fd = (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
  srand(1);
  for (int i = 0; i < NA; i++) in[i] = i < N ? (2.0 * rand() / RAND_MAX - 1) * 0x1.921fb54442d18p0 : in[i - N];
  printf("unit: %s\n%-6s %16s %16s %16s\n", fd >= 0 ? "core cycles" : GHZ ? "ns * GHZ" : "ns", "f", "CORE-MATH",
         "present _cr", "prototype");
#define X(f) { double l[3], t[3]; run(cr_##f, reps, l, t); run(mathri_##f##_cr, reps, l + 1, t + 1); \
    run(proto_##f, reps, l + 2, t + 2); \
    printf("%-6s %8.2f /%6.2f %8.2f /%6.2f %8.2f /%6.2f\n", #f, l[0], t[0], l[1], t[1], l[2], t[2]); fflush(stdout); }
  X(exp) X(exp2) X(exp10) X(expm1) X(sinh) X(cosh) X(tanh)
  return 0;
}
