/* Check and time the prototypes of tests/proto/log64_fast.h.
 *
 *   B=build/proto; make -C c -j BUILD=$PWD/$B CC=clang CFLAGS='-O3 -march=x86-64-v3 -DMATHRI_IMPLS=1'
 *   CM=../core-math/src/binary64; CF="-O3 -march=x86-64-v3 -ffp-contract=off -fno-math-errno"
 *   for f in log log2 log10 log1p asinh acosh atanh; do clang -O3 -march=x86-64-v3 -frounding-math -w -c $CM/$f/$f.c -o $B/cr_$f.o; done
 *   clang $CF -DLOG64_PROBE tests/proto/log64_fast.c $B/cr_*.o $B/libmathri.a -lmpfr -lgmp -lm -lpthread -o $B/check
 *   clang $CF tests/proto/log64_fast.c $B/cr_*.o $B/libmathri.a -lm -o $B/bench
 *
 *   check [N [THREADS]]   per function: N inputs of each class against CORE-MATH's correctly rounded
 *                         function (a difference is a failure), N/16 of each against MPFR for the
 *                         error of h + l over the test's e; prints the slow calls and max err/e
 *   bench                 latency and throughput in TSC cycles, on the inputs of tests/bench_table.c */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "log64_fast.h"
/* LOG64_VAR: the variants of log64_var.h, in place of the prototypes of log and atanh (LOG64_VAR=1:
 * atanh 6b, 2: 6c, 3: 6d). */
#ifdef LOG64_VAR
#include "log64_var.h"
#define proto_log proto_log_1b
#if LOG64_VAR == 1
#define proto_atanh proto_atanh_6b
#elif LOG64_VAR == 2
#define proto_atanh proto_atanh_6c
#else
#define proto_atanh proto_atanh_6d
#endif
#endif

typedef double (*fn)(double);
double cr_log(double), cr_log2(double), cr_log10(double), cr_log1p(double), cr_asinh(double),
    cr_acosh(double), cr_atanh(double);
/* LOG64_NEW: the certified programs, printed as mathri_new_<f>, in place of the prototypes. */
#ifdef LOG64_NEW
double mathri_new_log(double), mathri_new_log2(double), mathri_new_log10(double), mathri_new_log1p(double),
    mathri_new_asinh(double), mathri_new_acosh(double), mathri_new_atanh(double);
#define proto_log mathri_new_log
#define proto_log2 mathri_new_log2
#define proto_log10 mathri_new_log10
#define proto_log1p mathri_new_log1p
#define proto_asinh mathri_new_asinh
#define proto_acosh mathri_new_acosh
#define proto_atanh mathri_new_atanh
#endif
static const struct { const char *name; fn proto, old, cm; } F[] = {
  {"log", proto_log, mathri_impl_log_cr, cr_log}, {"log2", proto_log2, mathri_impl_log2_cr, cr_log2},
  {"log10", proto_log10, mathri_impl_log10_cr, cr_log10}, {"log1p", proto_log1p, mathri_impl_log1p_cr, cr_log1p},
  {"asinh", proto_asinh, mathri_impl_asinh_cr, cr_asinh}, {"acosh", proto_acosh, mathri_impl_acosh_cr, cr_acosh},
  {"atanh", proto_atanh, mathri_impl_atanh_cr, cr_atanh}};
enum { NF = 7 };

static uint64_t next(uint64_t *s) { /* splitmix64 */
  uint64_t z = (*s += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31);
}
static double unif(uint64_t *s, double a, double b) { return a + (double)(next(s) >> 11) * 0x1p-53 * (b - a); }

#ifdef LOG64_PROBE
#include <mpfr.h>
#include <pthread.h>
enum { NC = 5 };
static const char *cls[NC] = {"any word", "bench", "near 1 / small", "cell ends", "exact cases, powers"};

static double input(int f, int c, uint64_t *s, uint64_t i) {
  double sg = next(s) & 1 ? -1 : 1;
  switch (c) {
  case 0: /* every exponent of the domain, both signs where there are two */
    if (f < 3) return dbl(next(s) >> 1);
    if (f == 3) return next(s) & 1 ? dbl(next(s) >> 1) : -dbl(next(s) % UINT64_C(0x3ff0000000000000));
    if (f == 4) return dbl(next(s));
    if (f == 5) return dbl(UINT64_C(0x3ff0000000000000) + next(s) % UINT64_C(0x4000000000000000));
    return sg * dbl(next(s) % UINT64_C(0x3ff0000000000000));
  case 1: { double x = unif(s, 0, 1.5707963267948966);
    if (f < 4) return x; if (f == 4) return sg * x; if (f == 5) return 1 + x; return sg * unif(s, 0, 1); }
  case 2: { double t = ldexp(unif(s, 1, 2), -(int)(next(s) % 54));
    if (f < 3) return 1 + sg * t / 2; if (f == 5) return 1 + t; if (f == 6) return next(s) & 1 ? sg * t / 2 : sg * (1 - t / 2);
    if (f == 3) return next(s) & 1 ? sg * t / 2 : -1 + t; return sg * t; }
  case 3: { /* within a few ulps of an end of an interval of the kernel's argument */
    uint64_t w = UINT64_C(0x3fe66aaaaaaaaaab) + ((next(s) & 127) << 45) + (next(s) & 15) - 8;
    double X = ldexp(dbl(w), f < 3 ? (int)(next(s) % 2000) - 1000 : (int)(next(s) % 60));
    if (f < 3) return X; if (f == 3) return X - 1; if (f == 4) return sg * (X - 1 / X) / 2;
    if (f == 5) return (X + 1 / X) / 2; return sg * (X - 1) / (X + 1); }
  default:
    if (f == 1) return ldexp(1, (int)(i % 2098) - 1074);
    if (f == 2) { double x = 1; for (uint64_t k = i % 23; k; k--) x *= 10; return x; }
    { double x = ldexp(1, (int)(i % 2098) - 1074); x = dbl(bits(x) + (next(s) & 7) - (i % 2098 ? 3 : 0));
      if (f == 5 && x < 1) x = 1 + x; if (f == 6 && x >= 1) x = 1 / x; return f == 3 || f == 4 || f == 6 ? sg * x : x; }
  }
}

typedef struct { int f, c; uint64_t n, seed, bad, slow, tot; double worst, wx, badx; } job;
static void exact(int f, mpfr_t r, double x) {
  mpfr_set_d(r, x, MPFR_RNDN);
  switch (f) {
  case 0: mpfr_log(r, r, MPFR_RNDN); break; case 1: mpfr_log2(r, r, MPFR_RNDN); break;
  case 2: mpfr_log10(r, r, MPFR_RNDN); break; case 3: mpfr_log1p(r, r, MPFR_RNDN); break;
  case 4: mpfr_abs(r, r, MPFR_RNDN); mpfr_asinh(r, r, MPFR_RNDN); break;
  case 5: mpfr_acosh(r, r, MPFR_RNDN); break;
  default: mpfr_atanh(r, r, MPFR_RNDN); mpfr_mul_2ui(r, r, 1, MPFR_RNDN); }
}
static void *run(void *p) {
  job *J = p; uint64_t s = J->seed; mpfr_t r; mpfr_init2(r, 200);
  for (uint64_t i = 0; i < J->n; i++) {
    double x = input(J->f, J->c, &s, i); probe_slow = 0; probe_e = 0;
    double y = F[J->f].proto(x), z = F[J->f].cm(x); J->tot++; J->slow += probe_slow;
    if (bits(y) != bits(z) && !(y != y && z != z)) { J->bad++; J->badx = x; }
    if ((i & 15) == 0 || J->c == 4) { /* also for a rejected input, whose probe is reset: redone below */
      if (probe_slow || !(probe_e > 0)) continue;
      exact(J->f, r, x); mpfr_sub_d(r, r, probe_h, MPFR_RNDN); mpfr_sub_d(r, r, probe_l, MPFR_RNDN);
      double q = fabs(mpfr_get_d(r, MPFR_RNDN)) / probe_e; if (q > J->worst) J->worst = q, J->wx = x; }
  }
  mpfr_clear(r); mpfr_free_cache(); return 0;
}
int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 0) : 1000000; int nt = argc > 2 ? atoi(argv[2]) : 4, bad = 0;
  for (int f = 0; f < NF; f++) for (int c = 0; c < NC; c++) {
    job J[64]; pthread_t t[64]; if (nt > 64) nt = 64; job a = {0};
    for (int k = 0; k < nt; k++) { J[k] = (job){f, c, n / nt, 1000003u * f + 1009u * c + k, 0, 0, 0, 0, 0, 0}; pthread_create(&t[k], 0, run, &J[k]); }
    for (int k = 0; k < nt; k++) { pthread_join(t[k], 0); a.bad += J[k].bad; a.slow += J[k].slow; a.tot += J[k].tot;
      if (J[k].bad) a.badx = J[k].badx; if (J[k].worst > a.worst) a.worst = J[k].worst, a.wx = J[k].wx; }
    printf("%-6s %-20s %9llu inputs  wrong %llu  slow %.3e  max err/e %.3f at %a\n", F[f].name, cls[c],
      (unsigned long long)a.tot, (unsigned long long)a.bad, (double)a.slow / a.tot, a.worst, a.wx);
    if (a.bad) printf("  WRONG at %a\n", a.badx), bad = 1; fflush(stdout); }
  return bad;
}
#else
#include <x86intrin.h>
enum { M = 1 << 16 };
static double in[M], out[M];
static double tsc(fn g, int lat) {
  double best = 1e30;
  for (int rep = 0; rep < 30; rep++) {
    for (int i = M - 1; i > 0; i--) { static uint64_t s = 5; int j = (int)(next(&s) % (uint64_t)(i + 1)); double t = in[i]; in[i] = in[j]; in[j] = t; }
    unsigned a; uint64_t t0 = __rdtscp(&a);
    if (lat) { double y = 0; for (int i = 0; i < M; i++) y = g(in[i] + y * 0x1p-200); out[0] = y; }
    else for (int i = 0; i < M; i++) out[i] = g(in[i]);
    double t = (double)(__rdtscp(&a) - t0) / M; if (t < best) best = t;
  }
  return best;
}
int main(void) {
  printf("%-6s %18s %18s %18s   (TSC cycles, latency / throughput)\n", "", "prototype", "present _cr", "CORE-MATH");
  for (int f = 0; f < NF; f++) {
    uint64_t s = 7;
    for (int i = 0; i < M; i++) { double x = unif(&s, -1.5707963267948966, 1.5707963267948966);
      in[i] = f < 4 ? fabs(x) : f == 5 ? 1 + fabs(x) : f == 6 ? x / 1.5707963267948966 : x; }
    fn g[3] = {F[f].proto, F[f].old, F[f].cm}; printf("%-6s", F[f].name);
    for (int k = 0; k < 3; k++) { double l = tsc(g[k], 1), t = tsc(g[k], 0); printf("   %6.1f / %5.1f ", l, t); }
    printf("\n"); fflush(stdout); }
}
#endif
