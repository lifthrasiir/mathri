/* Time the variants of tests/proto/log64_var.h against the prototypes they vary and, with LOG64_NEW, the
 * library's certified programs: mathri_atanh_cr is 6b, mathri_atanh_cr_ln the one before it. With the objects of tests/proto/log64_fast.c:
 *
 *   for k in 1 2; do clang $CF -DLOG64_PROBE -DLOG64_VAR=$k tests/proto/log64_fast.c $B/cr_*.o $B/libmathri.a \
 *     -lmpfr -lgmp -lm -lpthread -o $B/check_var$k; done      (run as check)
 *   clang $CF tests/proto/log64_var.c $B/libmathri.a -lm -o $B/bench_var
 *   (with -DLOG64_NEW where the library, built with -DMATHRI_IMPLS=1, has mathri_atanh_cr_ln)
 *
 * TSC cycles (ns where there is no TSC) on the inputs of tests/bench_table.c, the candidates in turn within
 * every round, the minimum and the median over the rounds: latency, throughput, and latency when 64
 * random lines of a 256 KB buffer are read between a call and the next, which push the tables out of L1
 * (less the time of the reads with an empty function: only the differences between rows mean something). Other code layouts: -falign-functions=N,
 * -falign-loops=N. */
#include <stdio.h>
#include <stdlib.h>
#if defined(__x86_64__)
#include <x86intrin.h>
static double now(void) { unsigned a; return (double)__rdtscp(&a); }
#else
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return 1e9 * (double)t.tv_sec + (double)t.tv_nsec; }
#endif
#include "log64_var.h"
typedef double (*fn)(double);
#ifdef LOG64_NEW
double mathri_impl_atanh_cr_ln(double);
#endif
static const struct { const char *name; fn f; int g; } C[] = {
  {"log", proto_log, 0}, {"log 1b (512, cubic)", proto_log_1b, 0},
#ifdef LOG64_NEW
  {"mathri_log_cr", mathri_impl_log_cr, 0},
#endif
  {"atanh", proto_atanh, 1}, {"atanh 6b (own table)", proto_atanh_6b, 1}, {"atanh 6c (log's table)", proto_atanh_6c, 1},
  {"atanh 6d (v beside w)", proto_atanh_6d, 1},
#ifdef LOG64_NEW
  {"mathri_atanh_cr_ln", mathri_impl_atanh_cr_ln, 1}, {"mathri_atanh_cr", mathri_impl_atanh_cr, 1},
#endif
};
enum { NC = sizeof C / sizeof *C, M = 1 << 14, ROUNDS = 401, LINES = 1 << 12 };
static double in[2][M], out[M], t[NC + 2][3][ROUNDS];
static uint64_t buf[LINES * 8] __attribute__((aligned(64)));
static uint64_t next(uint64_t *s) { uint64_t z = (*s += UINT64_C(0x9e3779b97f4a7c15)); z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb); return z ^ (z >> 31); }
static double unif(uint64_t *s, double a, double b) { return a + (double)(next(s) >> 11) * 0x1p-53 * (b - a); }
static __attribute__((noinline)) double none(double x) { volatile double y = x; return y; }
static double run(fn f, const double *x, int mode) {
  double y = 0, t0 = now(); uint64_t k = 1;
  if (mode == 0) for (int i = 0; i < M; i++) y = f(x[i] + y * 0x1p-200);
  else if (mode == 1) for (int i = 0; i < M; i++) out[i] = f(x[i]);
  else for (int i = 0; i < M; i++) {
    uint64_t w = 0; k += bits(y) & 1;
    for (int j = 0; j < 64; j++) { k = k * UINT64_C(6364136223846793005) + 1; w |= buf[(k >> 52) * 8]; }
    y = f(x[i] + y * 0x1p-200 + (double)(int64_t)w); }
  out[0] += y;
  return (now() - t0) / M;
}
static int cmp(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
int main(void) {
  uint64_t s = 7;
  for (int i = 0; i < M; i++) in[0][i] = unif(&s, 0, 1.5707963267948966), in[1][i] = unif(&s, -1, 1);
  for (int r = 0; r < ROUNDS; r++) for (int m = 0; m < 3; m++) for (int c = 0; c <= NC; c++) {
    int q = (c + r) % (NC + 1);
    t[q][m][r] = run(q < NC ? C[q].f : none, in[q < NC ? C[q].g : 0], m); }
  for (int c = 0; c <= NC; c++) for (int m = 0; m < 3; m++) qsort(t[c][m], ROUNDS, 8, cmp);
  printf("%-24s %15s %15s %15s   (minimum / median)\n", "", "latency", "throughput", "cold latency");
  for (int c = 0; c < NC; c++) { printf("%-24s", C[c].name);
    for (int m = 0; m < 3; m++) { double b = m == 2 ? t[NC][2][ROUNDS / 2] : 0; printf("   %5.1f / %5.1f", t[c][m][0] - b, t[c][m][ROUNDS / 2] - b); }
    printf("\n"); }
}
