/* Accuracy test of tests/proto/exp64.c.
 *
 *   check_exp64 FUNC N THREADS
 *
 * On N random inputs per class (uniform on |x| <= pi/2, the benchmark's; |x| log-uniform and uniform
 * on the first stage's range), the result must be CORE-MATH's cr_<f>; where the two differ MPFR
 * decides. On one input in 16 the kernel's error is measured with MPFR against the bound that its
 * rounding test allows. Prints per class: wrong results, the rate of second-stage calls, and the
 * largest kernel error in units of that bound's. Exits 1 on a wrong result.
 *
 * Build (see tests/proto/build_exp64.sh): with -DPROTO_STATS, exp64.c included. */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "exp64.c"
_Thread_local uint64_t proto_slow;

double cr_exp(double), cr_exp2(double), cr_exp10(double), cr_expm1(double), cr_sinh(double), cr_cosh(double),
    cr_tanh(double);

/* The value of a kernel as a sum of a product pair, for MPFR: v = c + a1*b1 + a2*b2, and the unit. */
typedef struct { double c, a1, b1, a2, b2, unit; } parts;
#define EK(f) static parts P_##f(double x) { ek k = ker_##f(x); return (parts){k.t, k.t, k.q, 0, 0, k.t * 0x1p-63}; }
EK(exp) EK(exp2) EK(exp10)
static parts P_expm1(double x) { mk k = ker_expm1(x); return (parts){k.A, k.t, k.q, 0, 0, k.t * 0x1p-63}; }
static parts P_sinh(double x) { hk k = ker_hyp(x);
  return (parts){k.D, mathri_fma(k.tp, k.qp, -(k.tm * k.qm)), 1, 0, 0, k.S * 0x1p-63}; }
static parts P_cosh(double x) { hk k = ker_hyp(x);
  return (parts){k.S, mathri_fma(k.tp, k.qp, k.tm * k.qm), 1, 0, 0, k.S * 0x1p-63}; }
static parts P_tanh(double x) { tk k = ker_tanh(x);
  return (parts){k.T, k.l, 1, 0, 0, mathri_fma(mathri_fabs(k.l), TANH_E, 0x1p-100)}; }

typedef struct {
  const char *name;
  double (*f)(double), (*cr)(double);
  int (*mp)(mpfr_t, const mpfr_t, mpfr_rnd_t);
  parts (*p)(double);
  double lo, hi, allowed; /* the first stage's range; the error allowed, in units */
} func;
static const func funcs[] = {
    {"exp", proto_exp, cr_exp, mpfr_exp, P_exp, 0x1p-54, 620, 3.968},
    {"exp2", proto_exp2, cr_exp2, mpfr_exp2, P_exp2, 0x1p-54, 900, 3.968},
    {"exp10", proto_exp10, cr_exp10, mpfr_exp10, P_exp10, 0x1p-54, 270, 5.195},
    {"expm1", proto_expm1, cr_expm1, mpfr_expm1, P_expm1, 0x1p-4, 8, 3.43},
    {"sinh", proto_sinh, cr_sinh, mpfr_sinh, P_sinh, 0x1p-4, 3.4, 4.86},
    {"cosh", proto_cosh, cr_cosh, mpfr_cosh, P_cosh, 0x1p-26, 3.4, 4.86},
    {"tanh", proto_tanh, cr_tanh, mpfr_tanh, P_tanh, 0x1p-4, 4, 1.0},
};
enum { NCLASS = 3 };
static const char *cls_name[NCLASS] = {"|x| <= pi/2", "log-uniform", "uniform"};

typedef struct { const func *f; int cls; uint64_t seed, n, wrong, ncr, slow; double err, errx, badx; } job;
static uint64_t next(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static void *run(void *arg) {
  job *j = arg;
  const func *f = j->f;
  uint64_t st = j->seed;
  mpfr_t x, v, t, w;
  mpfr_inits2(200, x, v, t, w, (mpfr_ptr)0);
  uint64_t blo = mathri_bits64(f->lo), bhi = mathri_bits64(f->hi);
  proto_slow = 0;
  for (uint64_t i = 0; i < j->n; i++) {
    uint64_t r = next(&st);
    double u = (double)(r >> 11) * 0x1p-53, xd;
    if (j->cls == 0) xd = u * 0x1.921fb54442d18p0;
    else if (j->cls == 1) xd = mathri_double(blo + (uint64_t)(((unsigned __int128)r * (bhi - blo)) >> 64));
    else xd = f->lo + u * (f->hi - f->lo);
    if (next(&st) & 1) xd = -xd;
    double y = f->f(xd), c = f->cr(xd);
    if (y != c || signbit(y) != signbit(c)) {
      mpfr_set_d(x, xd, MPFR_RNDN);
      f->mp(v, x, MPFR_RNDN);
      double m = mpfr_get_d(v, MPFR_RNDN); /* 200 bits: far past the hardest cases (about 2^-118) */
      if (y != m) { if (!j->wrong++) j->badx = xd; } else j->ncr++;
    }
    if (i % 16 == 0 && fabs(xd) >= f->lo && fabs(xd) < f->hi) {
      parts p = f->p(xd);
      mpfr_set_d(x, xd, MPFR_RNDN);
      f->mp(v, x, MPFR_RNDN);
      mpfr_set_d(t, p.a1, MPFR_RNDN); mpfr_mul_d(t, t, p.b1, MPFR_RNDN); mpfr_add_d(w, t, p.c, MPFR_RNDN);
      mpfr_sub(v, v, w, MPFR_RNDN);
      double e = fabs(mpfr_get_d(v, MPFR_RNDN)) / p.unit;
      if (e > j->err) { j->err = e; j->errx = xd; }
    }
  }
  j->slow = proto_slow;
  mpfr_clears(x, v, t, w, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}
int main(int argc, char **argv) {
  if (argc != 4) return 2;
  uint64_t n = strtoull(argv[2], 0, 0);
  int nt = atoi(argv[3]), bad = 0, found = 0;
  for (size_t k = 0; k < sizeof funcs / sizeof *funcs; k++) {
    if (strcmp(argv[1], funcs[k].name)) continue;
    found = 1;
    for (int c = 0; c < NCLASS; c++) {
      pthread_t th[64]; job js[64];
      for (int i = 0; i < nt; i++) {
        js[i] = (job){&funcs[k], c, 0x1234567u + 1000003u * (uint64_t)i + 7919u * (uint64_t)c, n / (uint64_t)nt, 0, 0, 0, 0, 0, 0};
        pthread_create(&th[i], 0, run, &js[i]);
      }
      job s = {0};
      for (int i = 0; i < nt; i++) {
        pthread_join(th[i], 0);
        s.n += js[i].n; s.wrong += js[i].wrong; s.ncr += js[i].ncr; s.slow += js[i].slow;
        if (js[i].err > s.err) s.err = js[i].err, s.errx = js[i].errx;
        if (js[i].wrong) s.badx = js[i].badx;
      }
      printf("%-6s %-12s n=%llu wrong=%llu cm-wrong=%llu second-stage=%.3f%% kernel-error=%.3f of %.3f (x=%a)\n",
             funcs[k].name, cls_name[c], (unsigned long long)s.n, (unsigned long long)s.wrong,
             (unsigned long long)s.ncr, 100.0 * (double)s.slow / (double)s.n, s.err, funcs[k].allowed, s.errx);
      if (s.wrong) printf("  WRONG, e.g. x=%a\n", s.badx);
      if (s.wrong || s.err > funcs[k].allowed) bad = 1;
      fflush(stdout);
    }
  }
  return found ? bad : 2;
}
