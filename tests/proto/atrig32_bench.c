/*
 * Latency and reciprocal throughput of the prototypes, the present programs and CORE-MATH, on the
 * inputs of tests/bench_table.c (docs/timings.md): |x| <= pi/2, |x| <= 1 for asin and acos,
 * |x|, |y| <= 1 for atan2. Core cycles from perf_event_open where the machine has it, else TSC
 * ticks; the minimum of short windows, so that another job on the machine disturbs little.
 *   atrig32_bench [FILTER]
 */
#include <linux/perf_event.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <x86intrin.h>

#define F1(f) extern float proto_##f(float), mathri_impl_##f##_cr(float), cr_##f(float);
#define F2(f) extern float proto_##f(float, float), mathri_impl_##f##_cr(float, float), cr_##f(float, float);
F1(asinf) F1(acosf) F1(asinpif) F1(acospif) F1(atanf) F1(atanpif) F2(atan2f) F2(atan2pif)

enum { N = 4096, WINDOWS = 4000 };
static float X[1 << 18], Y[1 << 18];
static int fd = -1;
static uint64_t cyc(void) {
  uint64_t v;
  if (fd >= 0 && read(fd, &v, 8) == 8) return v;
  unsigned a;
  return __rdtscp(&a);
}
static uint64_t s = 88172645463325252u;
static double rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return (double)(s >> 11) * 0x1p-53; }

#define WINDOW(best, body) do { \
  best = 1e9; \
  for (int w = 0; w < WINDOWS; w++) { \
    const float *x = X + (w * 64) % ((1 << 18) - N), *y = Y + (w * 64) % ((1 << 18) - N); (void)y; \
    uint64_t c0 = cyc(); body; c0 = cyc() - c0; \
    if ((double)c0 / N < best) best = (double)c0 / N; } } while (0)
static volatile float sink;
#define BENCH(name, C1, C2) do { double l, t; float z = 0; \
  WINDOW(l, for (int i = 0; i < N; i++) { float a = x[i] + z * 0x1p-100f; z = C1; }); \
  WINDOW(t, float q = 0; for (int i = 0; i < N; i++) q += C2; z += q); \
  sink = z; printf("%-24s %6.1f / %5.1f\n", name, l, t); } while (0)
#define B1(f) if (strstr(#f, flt)) { BENCH("new " #f, proto_##f(a), proto_##f(x[i])); \
  BENCH("old " #f, mathri_impl_##f##_cr(a), mathri_impl_##f##_cr(x[i])); \
  BENCH("CORE-MATH " #f, cr_##f(a), cr_##f(x[i])); }
#define B2(f) if (strstr(#f, flt)) { BENCH("new " #f, proto_##f(a, y[i]), proto_##f(x[i], y[i])); \
  BENCH("old " #f, mathri_impl_##f##_cr(a, y[i]), mathri_impl_##f##_cr(x[i], y[i])); \
  BENCH("CORE-MATH " #f, cr_##f(a, y[i]), cr_##f(x[i], y[i])); }
static void inputs(double r) {
  for (int i = 0; i < 1 << 18; i++) X[i] = (float)((2 * rnd() - 1) * r), Y[i] = (float)(2 * rnd() - 1);
}
int main(int argc, char **argv) {
  const char *flt = argc > 1 ? argv[1] : "";
  struct perf_event_attr p = {.type = PERF_TYPE_HARDWARE, .size = sizeof p,
    .config = PERF_COUNT_HW_CPU_CYCLES, .exclude_kernel = 1, .exclude_hv = 1};
  fd = (int)syscall(SYS_perf_event_open, &p, 0, -1, -1, 0);
  printf("%s, latency / throughput\n", fd >= 0 ? "core cycles" : "TSC ticks");
  inputs(1.5707963);
  B1(atanf) B1(atanpif)
  inputs(1);
  B1(asinf) B1(acosf) B1(asinpif) B1(acospif) B2(atan2f) B2(atan2pif)
}
