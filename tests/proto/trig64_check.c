/* Checks trig64.h: every result against CORE-MATH (MPFR decides where the two differ), the share of
 * second-stage calls, and, on a sample, the first stage's relative error against MPFR.
 *
 * Usage: trig64_check F N NERR THREADS   (F: sin cos tan sinpi cospi tanpi; N inputs per class,
 *                                         NERR of them with the error against MPFR)
 * Build: tests/proto/run_trig64.sh */
#define P_COUNT 1
#include "trig64.h"
#include <mpfr.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

__thread uint64_t p_slow;
double cr_sin(double), cr_cos(double), cr_tan(double);
double cr_sinpi(double), cr_cospi(double), cr_tanpi(double);

typedef int (*mp_fn)(mpfr_t, const mpfr_t, mpfr_rnd_t);
/* The first stage's value as an exact sum a + b*c (tan) or a + b. */
static void k_sin(double x, double *a, double *b, double *c) { p_dd d = p_sin_k(x); *a = d.h; *b = d.l; *c = 1; }
static void k_cos(double x, double *a, double *b, double *c) { p_dd d = p_cos_k(x); *a = d.h; *b = d.l; *c = 1; }
static void k_sinpi(double x, double *a, double *b, double *c) { p_dd d = p_pi_k(x, 0); *a = d.h; *b = d.l; *c = 1; }
static void k_cospi(double x, double *a, double *b, double *c) { p_dd d = p_pi_k(x, 64); *a = d.h; *b = d.l; *c = 1; }
static void k_tan(double x, double *a, double *b, double *c) { p_quot q = p_tan_q(p_red2(x)); *a = q.q0; *b = q.rho; *c = q.inv; }
static void k_tanpi(double x, double *a, double *b, double *c) {
  const double z = x + 0x1.8p45; p_quot q = p_tan_q(p_redpi(z, x - (z - 0x1.8p45))); *a = q.q0; *b = q.rho; *c = q.inv; }

static const struct { const char *name; double (*f)(double), (*ref)(double); mp_fn mp;
  void (*k)(double, double *, double *, double *); int pi, tan; } F[] = {
  {"sin", proto_sin, cr_sin, mpfr_sin, k_sin, 0, 0}, {"cos", proto_cos, cr_cos, mpfr_cos, k_cos, 0, 0},
  {"tan", proto_tan, cr_tan, mpfr_tan, k_tan, 0, 1}, {"sinpi", proto_sinpi, cr_sinpi, mpfr_sinpi, k_sinpi, 1, 0},
  {"cospi", proto_cospi, cr_cospi, mpfr_cospi, k_cospi, 1, 0}, {"tanpi", proto_tanpi, cr_tanpi, mpfr_tanpi, k_tanpi, 1, 1}};

static uint64_t next(uint64_t *s) { uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u; z = (z ^ (z >> 27)) * 0x94d049bb133111ebu; return z ^ (z >> 31); }

enum { BENCH, CWEXP, NEARZERO, NEARNODE, ANY, NC };
static const char *cname[NC] = {"|x|<=pi/2 (pi: 1/2)", "all exponents of stage 1", "near k pi/2 (k/2)", "near K pi/128, cell ends", "any word"};

static double input(int cls, int pi, uint64_t *s) {
  const uint64_t r = next(s), m = next(s);
  switch (cls) {
  case BENCH: { double u = (double)(int64_t)m * 0x1p-63; return u * (pi ? 0.5 : 0x1.921fb54442d18p0); }
  case CWEXP: { const int lo = pi ? -60 : -27, hi = pi ? 42 : 29;
    return p_dbl((m & 0x800fffffffffffffu) | (uint64_t)(lo + (int)(r % (unsigned)(hi - lo + 1)) + 1023) << 52); }
  case NEARZERO: case NEARNODE: {
    const int bits = 1 + (int)(r % (pi ? 40 : 28));
    double k = (double)(next(s) >> (64 - bits));
    if (cls == NEARNODE) k += (m >> 63) * 0.5; /* a node, or the middle between two */
    const double step = (pi ? 0.5 : 0x1.921fb54442d18p0) / (cls == NEARNODE ? 64 : 1);
    double x = k * step;
    const int j = (int)((r >> 32) % 48);
    x = p_dbl(p_bits(x) + ((m >> 1 & 1) ? 1 : -1) * (int64_t)((m >> 8) & ((UINT64_C(1) << j) - 1)));
    return (m & 1) ? -x : x; }
  default: return p_dbl(m); }
}

typedef struct { int f, cls; uint64_t seed, n, nerr, bad, slow, core; double first, err, at; } job;
static void *run(void *a) {
  job *j = a; uint64_t s = j->seed; p_slow = 0;
  mpfr_t x, y, t, u; mpfr_inits2(400, x, y, t, u, (mpfr_ptr)0);
  for (uint64_t i = 0; i < j->n; i++) {
    const double xd = input(j->cls, F[j->f].pi, &s);
    const double g = F[j->f].f(xd), w = F[j->f].ref(xd);
    if (p_bits(g) != p_bits(w) && !(isnan(g) && isnan(w))) {
      mpfr_set_d(x, xd, MPFR_RNDN); F[j->f].mp(y, x, MPFR_RNDN);
      const double e = mpfr_get_d(y, MPFR_RNDN);
      if (p_bits(e) == p_bits(g)) j->core++; else if (!j->bad++) j->first = xd;
    }
    if (i < j->nerr && (F[j->f].pi ? p_inpi(xd) : p_in(xd, 997))) {
      double b, c, h; F[j->f].k(xd, &h, &b, &c);
      mpfr_set_d(x, xd, MPFR_RNDN); F[j->f].mp(y, x, MPFR_RNDN);
      if (mpfr_zero_p(y) || !mpfr_number_p(y)) continue;
      const double yd = mpfr_get_d(y, MPFR_RNDN);
      if (!F[j->f].pi && (!p_gate(xd, yd) || (F[j->f].tan && fabs(yd) >= 0x1p9))) continue;
      if (!isfinite(h)) continue;
      mpfr_set_d(t, b, MPFR_RNDN); mpfr_mul_d(t, t, c, MPFR_RNDN); mpfr_add_d(t, t, h, MPFR_RNDN);
      mpfr_sub(t, t, y, MPFR_RNDN); mpfr_div(t, t, y, MPFR_RNDN);
      const double r = fabs(mpfr_get_d(t, MPFR_RNDN));
      if (r > j->err) { j->err = r; j->at = xd; }
    }
  }
  j->slow = p_slow; mpfr_clears(x, y, t, u, (mpfr_ptr)0); return 0;
}
int main(int ac, char **av) {
  if (ac < 5) return 2;
  const uint64_t n = strtoull(av[2], 0, 0), ne = strtoull(av[3], 0, 0); const int th = atoi(av[4]);
  int fail = 0;
  for (int f = 0; f < 6; f++) if (!strcmp(av[1], F[f].name)) for (int c = 0; c < NC; c++) {
    pthread_t p[64]; job j[64]; job r = {0};
    for (int i = 0; i < th; i++) { j[i] = (job){f, c, 1000003u * (uint64_t)(i + 1) + 77u * (uint64_t)c, n / th, ne / th, 0, 0, 0, 0, 0, 0};
      pthread_create(&p[i], 0, run, &j[i]); }
    for (int i = 0; i < th; i++) { pthread_join(p[i], 0); r.slow += j[i].slow; r.core += j[i].core;
      if (j[i].bad && !r.bad) r.first = j[i].first;
      r.bad += j[i].bad; if (j[i].err > r.err) { r.err = j[i].err; r.at = j[i].at; } }
    printf("%-6s %-26s %9llu inputs  wrong %llu  stage 2 %.4f%%", F[f].name, cname[c], (unsigned long long)n,
      (unsigned long long)r.bad, 100.0 * (double)r.slow / (double)n);
    if (r.err > 0) printf("  stage 1 error 2^%.2f at %a", log2(r.err), r.at);
    if (r.core) printf("  (CORE-MATH wrong: %llu)", (unsigned long long)r.core);
    if (r.bad) { printf("  first %a", r.first); fail = 1; }
    puts(""); fflush(stdout);
  }
  return fail;
}
