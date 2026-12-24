/* Checks the prototype tests/proto/powf.c in round-to-nearest.

     ./check_powf err N       the relative error of the kernel against MPFR
     ./check_powf cmp N       bit for bit against CORE-MATH's cr_powf, and the share of slow calls
     ./check_powf wc FILE     the same on the pairs of CORE-MATH's powf.wc

   THREADS threads (default 4); SEED=n changes their seeds. */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
float proto_powf(float, float), cr_powf(float, float);
int proto_powf_kern(float, float, double *);
extern long proto_nslowf;
static uint32_t b32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static uint64_t next(uint64_t *s) {
  uint64_t z = (*s += UINT64_C(0x9e3779b97f4a7c15));
  z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
  return z ^ (z >> 31);
}
static double uni(uint64_t *s) { return (double)(next(s) >> 11) * 0x1p-53; }
#define NK 5
static const char *const KN[NK] = {"bench", "wide", "near 1", "words", "exact"};
static void pair(uint64_t *s, int c, float *x, float *y) {
  switch (c) {
  case 0: *x = (float)(uni(s) * 1.5707963267948966); *y = (float)(uni(s) * 8 - 4); break;
  case 1: *x = f32(UINT32_C(0x00800000) + (uint32_t)(next(s) % UINT32_C(0x7f000000)));
          *y = (float)((uni(s) * 2 - 1) * 152 / log2(*x)); break;
  case 2: *x = (float)(1 + ldexp(uni(s) * 2 - 1, -1 - (int)(next(s) % 23)));
          *y = (float)((uni(s) * 2 - 1) * 130 / log2(*x)); break;
  case 3: *x = f32((uint32_t)next(s)); *y = f32((uint32_t)next(s)); break;
  default: *x = (float)(next(s) % 600 + 1); if (next(s) & 1) *x = ldexpf(*x, -(int)(next(s) % 9));
           *y = (float)((int)(next(s) % 31) - 8) * (next(s) & 1 ? 1 : 0.5f); break;
  }
}
struct job { pthread_t t; long n; const char *mode; uint64_t seed; double mx[NK]; long cnt[NK], bad, tot; };
static void one(struct job *J, float x, float y) {
  const float w = cr_powf(x, y), g = proto_powf(x, y);
  J->tot++;
  if (b32(w) != b32(g) && !(isnan(w) && isnan(g)) && J->bad++ < 5) printf("BAD x=%a y=%a want %a got %a\n", x, y, w, g);
}
static void *run(void *p) {
  struct job *J = p; uint64_t s = J->seed; float x, y;
  if (!strcmp(J->mode, "err")) {
    mpfr_t X, Y, Z; mpfr_inits2(160, X, Y, Z, (mpfr_ptr)0);
    for (long i = 0; i < J->n; i++) {
      const int c = (int)(i % NK); double E; pair(&s, c, &x, &y);
      if (!(x >= 0x1p-126f) || isinf(x) || x == 1 || !isfinite(y) || y == 0 || !proto_powf_kern(x, y, &E)) continue;
      mpfr_set_flt(X, x, MPFR_RNDN); mpfr_set_flt(Y, y, MPFR_RNDN); mpfr_pow(Z, X, Y, MPFR_RNDN);
      mpfr_d_div(Z, E, Z, MPFR_RNDN); mpfr_sub_ui(Z, Z, 1, MPFR_RNDN);
      const double q = fabs(mpfr_get_d(Z, MPFR_RNDN)); if (!(q <= J->mx[c])) J->mx[c] = q; J->cnt[c]++;
    }
  } else for (long i = 0; i < J->n; i++) { pair(&s, (int)(i % NK), &x, &y); one(J, x, y); }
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
      float x = strtof(l, &e); if (*e != ',') continue;
      float y = strtof(e + 1, &q); if (q != e + 1) one(J, x, y);
    }
    printf("powf.wc: %ld pairs, %ld wrong; slow %ld\n", J->tot, J->bad, proto_nslowf);
    return J->bad != 0;
  }
  const long N = atol(v[2]); long bad = 0, tot = 0;
  for (int k = 0; k < NK && strcmp(v[1], "err"); k++) {
    uint64_t s = S; float x, y, z = 0; proto_nslowf = 0;
    for (long i = 0; i < 1000000; i++) { pair(&s, k, &x, &y); z += proto_powf(x, y); }
    printf("%-8s slow %.4f%% (%d)\n", KN[k], proto_nslowf / 1e4, z != 0);
  }
  for (int i = 0; i < T; i++) { J[i].n = N / T, J[i].mode = v[1], J[i].seed = S * 1000003 + i * UINT64_C(0x123456789abcdef); pthread_create(&J[i].t, 0, run, J + i); }
  for (int i = 0; i < T; i++) { pthread_join(J[i].t, 0); bad += J[i].bad, tot += J[i].tot; }
  if (!strcmp(v[1], "err")) for (int k = 0; k < NK; k++) {
    double m = 0; long n = 0;
    for (int i = 0; i < T; i++) { if (J[i].mx[k] > m) m = J[i].mx[k]; n += J[i].cnt[k]; }
    printf("%-8s %9ld  max relative error 2^%.2f\n", KN[k], n, log2(m)); bad += m >= 0x1p-38;
  } else printf("%ld pairs, %ld wrong\n", tot, bad);
  return bad != 0;
}
