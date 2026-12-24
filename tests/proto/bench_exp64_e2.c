/* What the double-double second stage of tests/proto/exp64_e2.h saves over the present program as the
 * second stage of expm1, sinh, cosh and tanh, for |x| <= pi/2 and over the first stage's whole range:
 *
 * - on the inputs whose first test fails, the time of a call of either second stage;
 * - on all inputs, that of the function with either, in alternating repetitions.
 *
 * ns, latency (chained as in tests/bench_table.c) / throughput, medians and minima over the repetitions.
 * Compiled twice in one: exp64.c with PROTO_E2 defined and not. Usage: bench_exp64_e2 [REPS] (default 41) */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#define PROTO_E2
#define proto_expm1 e2v_expm1
#define proto_sinh e2v_sinh
#define proto_cosh e2v_cosh
#define proto_tanh e2v_tanh
#include "exp64.c"
double base_expm1(double), base_sinh(double), base_cosh(double), base_tanh(double);
#define N (1 << 16)
static double in[N];
static uint64_t s = 0x9e3779b97f4a7c15u;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return 1e9 * (double)t.tv_sec + (double)t.tv_nsec; }
static int cmp(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
volatile double sink;
static double out[N];
static void shuffle(int n) {
  for (int i = n - 1; i > 0; i--) { int j = (int)(rnd() % (uint64_t)(i + 1)); double t = in[i]; in[i] = in[j]; in[j] = t; }
}
static __attribute__((noinline)) void once(double (*f)(double), int n, double *lat, double *thr) {
  double c0 = now();
  for (int i = 0; i < n; i++) out[i] = f(in[i]);
  double c1 = now(), y = 0;
  for (int i = 0; i < n; i++) y = f(in[i] + y * 0x1p-200);
  double c2 = now();
  sink = y + out[0]; *thr = (c1 - c0) / n; *lat = (c2 - c1) / n;
}
static void both(const char *what, double (*a)(double), double (*b)(double), int n, int reps) {
  static double v[4][1001];
  for (int r = 0; r < reps; r++) {
    shuffle(n);
    if (r & 1) { once(b, n, &v[2][r], &v[3][r]); once(a, n, &v[0][r], &v[1][r]); }
    else { once(a, n, &v[0][r], &v[1][r]); once(b, n, &v[2][r], &v[3][r]); }
  }
  for (int i = 0; i < 4; i++) qsort(v[i], (size_t)reps, sizeof(double), cmp);
  printf("  %-14s present %6.1f /%6.2f (min %6.1f /%6.2f)   E2 %6.1f /%6.2f (min %6.1f /%6.2f)\n", what, v[0][reps / 2],
         v[1][reps / 2], v[0][0], v[1][0], v[2][reps / 2], v[3][reps / 2], v[2][0], v[3][0]);
}
/* Whether the first stage of f fails on x, by what the second stage counts. */
static double draw(double lo, double hi) {
  double u = lo + (double)(rnd() >> 11) * 0x1p-53 * (hi - lo);
  return rnd() & 1 ? -u : u;
}
static int fails_expm1(double x) { mk k = ker_expm1(x);
  return mathri_fma(k.t, k.q - EXPM1_DELTA, k.A) != mathri_fma(k.t, k.q + EXPM1_DELTA, k.A); }
static int fails_sinh(double x) { hk k = ker_hyp(x); double l = mathri_fma(k.tp, k.qp, -(k.tm * k.qm)), g = k.S * HYP_G;
  return k.D + (l - g) != k.D + (l + g); }
static int fails_cosh(double x) { hk k = ker_hyp(x); double l = mathri_fma(k.tp, k.qp, k.tm * k.qm), g = k.S * HYP_G;
  return k.S + (l - g) != k.S + (l + g); }
static int fails_tanh(double x) { tk k = ker_tanh(x); double y = k.T + k.l, d = (k.T - y) + k.l;
  double E = mathri_fma(mathri_fabs(k.l), TANH_E, 0x1p-100), ay = mathri_fabs(y); return ay - (mathri_fabs(d) + E) != ay; }
int main(int argc, char **argv) {
  int reps = argc > 1 ? atoi(argv[1]) : 41;
#define X(f, lo, top) { \
    double hi[2] = {0x1.921fb54442d18p0, top}; const char *nm[2] = {"|x| <= pi/2", "whole range"}; \
    for (int c = 0; c < 2; c++) { \
      long tries = 0; int n = 0; \
      while (n < N / 4) { double x = draw(lo, hi[c]); tries++; if (fails_##f(x)) in[n++] = x; } \
      printf("%s, %s: the first test fails on %.2f%% of [%g, %g]\n", #f, nm[c], 100.0 * n / (double)tries, lo, hi[c]); \
      both("2nd stage call", slow_##f, e2_##f, n, reps); \
      for (int i = 0; i < N; i++) in[i] = draw(c ? lo : 0, hi[c]); \
      both("all inputs", base_##f, e2v_##f, N, reps); fflush(stdout); } }
  X(expm1, 0.0625, 8.0) X(sinh, 0.0625, 3.4) X(cosh, 0.0625, 3.4) X(tanh, 0.0625, 4.0)
  return 0;
}
