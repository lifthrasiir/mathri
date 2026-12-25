/* Latency and reciprocal throughput, per call, of the prototypes of trig64.h, the present `_cr` and
 * `_p0` programs and CORE-MATH, on |x| <= pi/2, as tests/bench_table.c takes them: the latency chained
 * through x + y 2^-200, inputs shuffled so that no sequence repeats, the minimum over repetitions
 * spread over the run. In core cycles where perf_event_open works, else in TSC ticks (said on top).
 *
 * Usage: trig64_bench [FUNCTION...]; build: tests/proto/run_trig64.sh */
#include "trig64.h"
#include <linux/perf_event.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#ifdef __x86_64__
#include <x86intrin.h>
#endif

#define DECL(f) double cr_##f(double), mathri_impl_##f##_p0(double);
DECL(sin) DECL(cos) DECL(tan) DECL(sinpi) DECL(cospi) DECL(tanpi)
typedef double (*fn)(double);
#define ROW(f) {#f, {cr_##f, mathri_impl_##f##_cr, proto_##f, mathri_impl_##f##_p0}}
static const struct { const char *name; fn f[4]; } T[] = {ROW(sin), ROW(cos), ROW(sinpi), ROW(cospi), ROW(tan), ROW(tanpi)};
static const char *col[4] = {"CORE-MATH", "present _cr", "prototype", "present _p0"};

static int fd = -1;
static double ticks(void) {
  if (fd >= 0) { uint64_t v; if (read(fd, &v, sizeof v) == (ssize_t)sizeof v) return (double)v; }
#ifdef __x86_64__
  unsigned a; return (double)__rdtscp(&a);
#else
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return 1e9 * (double)t.tv_sec + (double)t.tv_nsec;
#endif
}
#define N 8192
#define REPS 400
static double x[N];
static uint64_t st = 12345;
static uint64_t next(void) { uint64_t z = (st += 0x9e3779b97f4a7c15u); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu; return z ^ (z >> 31); }
static volatile double sink;
int main(int ac, char **av) {
  struct perf_event_attr a; memset(&a, 0, sizeof a); a.type = PERF_TYPE_HARDWARE; a.size = sizeof a;
  a.config = PERF_COUNT_HW_CPU_CYCLES; a.exclude_kernel = 1; a.exclude_hv = 1;
  fd = (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
  printf("# latency / throughput per call in %s\n%-7s", fd >= 0 ? "core cycles" : "TSC ticks (no cycle counter)", "");
  for (int c = 0; c < 4; c++) printf("%20s", col[c]);
  puts("");
  double best[6][4][2]; for (int i = 0; i < 48; i++) ((double *)best)[i] = 1e300;
  for (int r = 0; r < REPS; r++) {
    for (int i = 0; i < N; i++) x[i] = (double)(int64_t)next() * 0x1p-63 * 0x1.921fb54442d18p0;
    for (int i = 0; i < 6; i++) {
      int on = ac < 2; for (int k = 1; k < ac; k++) on |= !strcmp(av[k], T[i].name);
      if (!on) continue;
      for (int c = 0; c < 4; c++) {
        const fn f = T[i].f[c]; double y = 0, s = 0;
        double t0 = ticks();
        for (int k = 0; k < N; k++) y = f(x[k] + y * 0x1p-200);
        double t1 = ticks();
        for (int k = 0; k < N; k++) s += f(x[k]);
        double t2 = ticks(); sink = y + s;
        if (t1 - t0 < best[i][c][0]) best[i][c][0] = t1 - t0;
        if (t2 - t1 < best[i][c][1]) best[i][c][1] = t2 - t1;
      }
    }
  }
  for (int i = 0; i < 6; i++) if (best[i][0][0] < 1e299) {
    printf("%-7s", T[i].name);
    for (int c = 0; c < 4; c++) printf("%11.1f /%7.1f", best[i][c][0] / N, best[i][c][1] / N);
    puts("");
  }
  return 0;
}
