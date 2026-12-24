/* Checks the prototype tests/proto/pow.c in round-to-nearest.

     ./check_pow err N         the error of both stages against MPFR, in units of their widths
     ./check_pow cmp N         proto_pow and proto_pow_now bit for bit against CORE-MATH's cr_pow
     ./check_pow wc FILE       the same on the pairs of CORE-MATH's pow.wc
     ./check_pow count N       the calls of the middle stage and of mathri_pow_cr on the inputs of
                               tests/bench_table.c (0 < x <= pi/2, |y| <= 4) and next to x = 1

   THREADS threads (default 4) with seeds of their own; SEED=n changes them. */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
double proto_pow(double, double), proto_pow_now(double, double), cr_pow(double, double);
int proto_pow_dd_mid(double, double, double *, double *, double *, int *);
int proto_pow_dd_fast(double, double, double *, double *, double *, int *);
extern long proto_nmid, proto_nslow;
static uint64_t b64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static double f64(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static uint64_t next(uint64_t *s) {
  uint64_t z = (*s += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31);
}
static double uni(uint64_t *s) { return (double)(next(s) >> 11) * 0x1p-53; }
#define NK 6
static const char *const KN[NK] = {"bench", "wide", "near 1", "next to 1", "|y| < 100", "exact"};
/* a pair of kind c */
static void pair(uint64_t *s, int c, double *x, double *y) {
  switch (c) {
  case 0: *x = uni(s) * 1.5707963267948966; *y = uni(s) * 8 - 4; break;
  case 1: *x = f64(UINT64_C(0x0010000000000000) + next(s) % UINT64_C(0x7fe0000000000000));
          *y = (uni(s) * 2 - 1) * 1074 / log2(*x); break;
  case 2: *x = 1 + ldexp(uni(s) * 2 - 1, -(int)(next(s) % 50));
          if (!(*x > 0)) *x = 0.75;
          *y = (uni(s) * 2 - 1) * 1024 / log2(*x); break;
  case 3: *x = f64(UINT64_C(0x3ff0000000000000) + next(s) % 4096 - 2048);
          *y = ldexp(uni(s) * 2 - 1, (int)(next(s) % 60)); break;
  case 4: *x = ldexp(1 + uni(s), (int)(next(s) % 20) - 10); *y = uni(s) * 200 - 100; break;
  default: *x = (double)(next(s) % 2000 + 1); if (next(s) & 1) *x = ldexp(*x, -(int)(next(s) % 12));
          *y = (double)(int64_t)(next(s) % 41 - 10) * (next(s) & 1 ? 1 : 0.5); break;
  }
}
struct job { pthread_t t; int id; long n; const char *mode; uint64_t seed; double mx[2][NK]; long cnt[2][NK], bad, tot; };
static void errs(struct job *J) {
  mpfr_t X, Y, Z, W;
  mpfr_inits2(300, X, Y, Z, W, (mpfr_ptr)0);
  uint64_t s = J->seed;
  for (long i = 0; i < J->n; i++) {
    const int c = (int)(i % NK);
    double x, y, a, b, e; int k;
    pair(&s, c, &x, &y);
    if (!(x > 0) || x == 1) continue;
    mpfr_set_d(X, x, MPFR_RNDN); mpfr_set_d(Y, y, MPFR_RNDN); mpfr_pow(Z, X, Y, MPFR_RNDN);
    for (int f = 0; f < 2; f++) {
      if (!(f ? proto_pow_dd_fast : proto_pow_dd_mid)(x, y, &a, &b, &e, &k)) continue;
      if (f) { mpfr_div_d(W, Z, a, MPFR_RNDN); mpfr_sub_ui(W, W, 1, MPFR_RNDN); }
      else { mpfr_mul_2si(W, Z, -k, MPFR_RNDN); mpfr_sub_d(W, W, a, MPFR_RNDN); }
      mpfr_sub_d(W, W, b, MPFR_RNDN); mpfr_div_d(W, W, e, MPFR_RNDN);
      const double q = fabs(mpfr_get_d(W, MPFR_RNDN));
      if (!(q <= J->mx[f][c])) J->mx[f][c] = q;
      J->cnt[f][c]++;
    }
  }
}
static void one(struct job *J, double x, double y) {
  const uint64_t w = b64(cr_pow(x, y)), g = b64(proto_pow(x, y)), h = b64(proto_pow_now(x, y));
  J->tot++;
  if ((w != g || w != h) && !(isnan(f64(w)) && isnan(f64(g)) && isnan(f64(h))) && J->bad++ < 5)
    printf("BAD x=%a y=%a want %a got %a now %a\n", x, y, f64(w), f64(g), f64(h));
}
static void *run(void *p) {
  struct job *J = p;
  uint64_t s = J->seed;
  double x, y;
  if (!strcmp(J->mode, "err")) errs(J);
  else for (long i = 0; i < J->n; i++) { pair(&s, (int)(i % NK), &x, &y); one(J, x, y); }
  return 0;
}
int main(int c, char **v) {
  if (c < 3) return 2;
  const int T = getenv("THREADS") ? atoi(getenv("THREADS")) : 4;
  const uint64_t S = getenv("SEED") ? strtoull(getenv("SEED"), 0, 0) : 1;
  static struct job J[64];
  if (!strcmp(v[1], "wc")) {
    FILE *f = fopen(v[2], "r"); char l[512]; if (!f) return 2;
    while (fgets(l, sizeof l, f)) {
      char *e, *q; if (*l == '#') continue;
      double x = strtod(l, &e); if (*e != ',') continue;
      double y = strtod(e + 1, &q); if (q != e + 1) one(J, x, y);
    }
    printf("pow.wc: %ld pairs, %ld wrong; middle %ld, slow %ld\n", J->tot, J->bad, proto_nmid, proto_nslow);
    return J->bad != 0;
  }
  const long N = atol(v[2]);
  if (!strcmp(v[1], "count")) {
    for (int k = 0; k < NK; k++) for (int f = 0; f < 2; f++) {
      uint64_t s = S; double x, y, z = 0; proto_nmid = proto_nslow = 0;
      for (long i = 0; i < N; i++) { pair(&s, k, &x, &y); z += (f ? proto_pow_now : proto_pow)(x, y); }
      printf("%-10s %-14s middle %.4f%%  slow %.4f%% (%d)\n", KN[k], f ? "present stage" : "POW-2",
             100. * proto_nmid / N, 100. * proto_nslow / N, z != 0);
    }
    return 0;
  }
  for (int i = 0; i < T; i++) { J[i].id = i, J[i].n = N / T, J[i].mode = v[1], J[i].seed = S * 1000003 + i * UINT64_C(0x123456789abcdef); pthread_create(&J[i].t, 0, run, J + i); }
  long bad = 0, tot = 0;
  for (int i = 0; i < T; i++) { pthread_join(J[i].t, 0); bad += J[i].bad, tot += J[i].tot; }
  if (!strcmp(v[1], "err")) {
    for (int f = 0; f < 2; f++) for (int k = 0; k < NK; k++) {
      double m = 0; long n = 0;
      for (int i = 0; i < T; i++) { if (J[i].mx[f][k] > m) m = J[i].mx[f][k]; n += J[i].cnt[f][k]; }
      printf("%-6s %-10s %9ld  max |error|/width = %.4f\n", f ? "fast" : "middle", KN[k], n, m);
      bad += m >= 1;
    }
  } else printf("%ld pairs, %ld wrong\n", tot, bad);
  return bad != 0;
}
