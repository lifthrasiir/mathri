/* Latency / reciprocal throughput of the prototypes of atrig64.c, the library's _cr functions and
 * CORE-MATH's, by the method of tests/bench_table.c: fresh shuffles of 2^18 inputs, the minimum of the
 * repetitions, the latency chained through the first argument (x + y*2^-200). Inputs: |x| <= pi/2 (atan,
 * atanpi), |x| <= 1 (the others, both arguments). In ns, and in core cycles where perf_event_open works.
 * Usage: bench_atrig64 [FUNCTION...] */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#define D1(f) double cr_##f(double); double proto_##f(double); double mathri_##f##_cr(double);
#define D2(f) double cr_##f(double, double); double proto_##f(double, double); double mathri_##f##_cr(double, double);
D1(asin) D1(acos) D1(asinpi) D1(acospi) D1(atan) D1(atanpi) D2(atan2) D2(atan2pi)
#define N (1 << 18)
#define REPS 9
static double X[N], Y[N];
static int fd = -1;
static uint64_t st = 7;
static uint64_t next(void) { uint64_t z = (st += 0x9e3779b97f4a7c15u); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu; return z ^ (z >> 31); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static double cyc(void) { uint64_t v; return fd >= 0 && read(fd, &v, 8) == 8 ? (double)v : -1; }
static void shuffle(double r) { for (int i = 0; i < N; i++) { X[i] = r * (double)(int64_t)next() * 0x1p-63; Y[i] = (double)(int64_t)next() * 0x1p-63; } }
static volatile double sink;
#define RUN(name, r, CALL) do { double b[4] = {1e99, 1e99, 1e99, 1e99};                              \
    for (int k = 0; k < REPS; k++) { double y = 0, s = 0, t, c;                                       \
      shuffle(r); t = now(); c = cyc();                                                               \
      for (int i = 0; i < N; i++) { const double a = X[i] + y * 0x1p-200, z = Y[i]; (void)z; y = CALL; } \
      c = cyc() - c; t = now() - t; sink = y; if (t < b[0]) b[0] = t; if (c < b[2]) b[2] = c;          \
      shuffle(r); t = now(); c = cyc();                                                               \
      for (int i = 0; i < N; i++) { const double a = X[i], z = Y[i]; (void)z; s += CALL; }             \
      c = cyc() - c; t = now() - t; sink = s; if (t < b[1]) b[1] = t; if (c < b[3]) b[3] = c; }        \
    printf("%-18s ns %7.2f / %6.2f", name, b[0] / N, b[1] / N);                                       \
    if (fd >= 0) printf("   cycles %7.1f / %6.1f", b[2] / N, b[3] / N);                                \
    puts(""); fflush(stdout); } while (0)
#define B1(f, r) if (on(#f, argc, argv)) { RUN("cr_" #f, r, cr_##f(a)); RUN("mathri_" #f "_cr", r, mathri_##f##_cr(a)); RUN("proto_" #f, r, proto_##f(a)); }
#define B2(f) if (on(#f, argc, argv)) { RUN("cr_" #f, 1, cr_##f(a, z)); RUN("mathri_" #f "_cr", 1, mathri_##f##_cr(a, z)); RUN("proto_" #f, 1, proto_##f(a, z)); }
static int on(const char *f, int argc, char **argv) { if (argc < 2) return 1;
  for (int i = 1; i < argc; i++) if (!strcmp(argv[i], f)) return 1; return 0; }
int main(int argc, char **argv) {
  struct perf_event_attr a; memset(&a, 0, sizeof a); a.type = PERF_TYPE_HARDWARE; a.size = sizeof a;
  a.config = PERF_COUNT_HW_CPU_CYCLES; a.exclude_kernel = 1; a.exclude_hv = 1;
  fd = (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
  B1(asin, 1) B1(acos, 1) B1(asinpi, 1) B1(acospi, 1) B1(atan, M_PI_2) B1(atanpi, M_PI_2) B2(atan2) B2(atan2pi)
}
