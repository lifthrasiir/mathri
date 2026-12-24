/* The prototypes of atrig64.c (or, with -DLIB, the library's mathri_<f>_cr) bit for bit against
 * CORE-MATH's correctly rounded functions (cr_<f>) on random inputs, and against MPFR where the two
 * differ and on one input in 64; in round-to-nearest. With -DPROTO_COUNT in both files it also
 * reports the share of inputs that take the second stage in each class.
 * Usage: check_atrig64 [N [THREADS [FUNCTION...]]]   (N inputs per function and class; all functions) */
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "../pool.h"
#ifdef LIB
#include "mathri.h"
#define F(f) mathri_##f##_cr
#else
#define F(f) proto_##f
#endif
#define D1(f) double cr_##f(double); double F(f)(double);
#define D2(f) double cr_##f(double, double); double F(f)(double, double);
D1(asin) D1(acos) D1(asinpi) D1(acospi) D1(atan) D1(atanpi) D2(atan2) D2(atan2pi)
#ifdef PROTO_COUNT
extern unsigned long long proto_slow;
#else
static unsigned long long proto_slow;
#endif
static uint64_t bits(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static double dbl(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static uint64_t next(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static double unif(uint64_t *s) { return (double)(int64_t)next(s) * 0x1p-63; }
typedef int (*mp1)(mpfr_t, const mpfr_t, mpfr_rnd_t);
typedef int (*mp2)(mpfr_t, const mpfr_t, const mpfr_t, mpfr_rnd_t);
#define R1(f) {#f, 1, F(f), cr_##f, 0, 0, mpfr_##f, 0}
#define R2(f) {#f, 2, 0, 0, F(f), cr_##f, 0, mpfr_##f}
static const struct { const char *name; int ar; double (*f)(double), (*g)(double);
  double (*f2)(double, double), (*g2)(double, double); mp1 m; mp2 m2; } fn[] = {
  R1(asin), R1(acos), R1(asinpi), R1(acospi), R1(atan), R1(atanpi), R2(atan2), R2(atan2pi)};
enum { C_UNIT, C_LOG, C_EDGE, C_WORD, NC };
static const char *cname[NC] = {"uniform [-1, 1]", "log-uniform", "thresholds, grid", "any word"};
typedef struct { int f, c; uint64_t seed, n, bad; double by, bx; } job;
static double arg(int c, uint64_t *s) {
  switch (c) {
  case C_UNIT: return unif(s);
  case C_LOG: return copysign(ldexp(1 + fabs(unif(s)), -(int)(next(s) % 70)), unif(s)) * 256;
  case C_EDGE: { /* within 50 ulps of a multiple of 1/256, of a 7- or 8-bit number, or of sqrt(k/256) */
    double x; uint64_t k = next(s);
    switch (k & 3) {
    case 0: x = (double)(1 + (k >> 2) % 256) / 256; break;
    case 1: x = ldexp(128 + (k >> 2) % 128, -(int)((k >> 20) % 20)); break;
    case 2: x = sqrt((double)(1 + (k >> 2) % 256) / 256); break;
    default: x = 1 - ldexp((double)(1 + (k >> 2) % 256), -9 - (int)((k >> 20) % 44)); }
    x = dbl(bits(x) + next(s) % 101 - 50);
    return next(s) & 1 ? -x : x; }
  default: return dbl(next(s));
  }
}
static void *run(void *p) {
  job *j = p; uint64_t s = j->seed; mpfr_t a, b, r; mpfr_inits2(160, a, b, r, (mpfr_ptr)0);
  for (uint64_t i = 0; i < j->n; i++) {
    double x = arg(j->c, &s), y = 0, u, v;
    if (fn[j->f].ar == 2) {
      y = arg(j->c, &s);
      if (j->c == C_EDGE && i & 1) y = dbl(bits(x * exp2(-(double)(next(&s) % 256) / 64)) + next(&s) % 101 - 50);
      u = fn[j->f].f2(y, x); v = fn[j->f].g2(y, x);
    } else { u = fn[j->f].f(x); v = fn[j->f].g(x); }
    if (bits(u) == bits(v) && (i & 63 || !isfinite(v) || fabs(v) < 0x1p-1000)) continue;
    if (u != u && v != v) continue;
    mpfr_set_d(a, x, MPFR_RNDN); mpfr_set_d(b, y, MPFR_RNDN);
    if (fn[j->f].ar == 2) fn[j->f].m2(r, b, a, MPFR_RNDN); else fn[j->f].m(r, a, MPFR_RNDN);
    if (bits(mpfr_get_d(r, MPFR_RNDN)) != bits(u) && !j->bad++) { j->bx = x; j->by = y; }
  }
  mpfr_clears(a, b, r, (mpfr_ptr)0); mpfr_free_cache();
  return 0;
}
int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000; int T = argc > 2 ? atoi(argv[2]) : 4, fail = 0;
  for (int f = 0; f < 8; f++) for (int c = 0; c < NC; c++) {
    int on = argc <= 3;
    for (int i = 3; i < argc; i++) on |= strcmp(argv[i], fn[f].name) == 0;
    if (!on) continue;
    job jobs[POOL_JOBS]; uint64_t bad = 0; int k = 0;
    for (int i = 0; i < POOL_JOBS; i++) jobs[i] = (job){.f = f, .c = c, .seed = 1000u * (uint64_t)(f * NC + c) + (uint64_t)i, .n = pool_share(n, i, POOL_JOBS)};
    proto_slow = 0;
    pool_run(jobs, sizeof *jobs, POOL_JOBS, T, run);
    for (int i = 0; i < POOL_JOBS; i++) { bad += jobs[i].bad; if (jobs[i].bad) k = i; }
    printf("%-8s %-18s %10llu inputs, %llu wrong", fn[f].name, cname[c], (unsigned long long)n, (unsigned long long)bad);
    if (bad) printf(" (y=%a x=%a)", jobs[k].by, jobs[k].bx);
#ifdef PROTO_COUNT
    printf(", second stage %.3f%%", 100.0 * (double)proto_slow / (double)n);
#endif
    puts(""); fail |= bad != 0;
  }
  return fail;
}
