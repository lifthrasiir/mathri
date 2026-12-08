/* Exhaustive check of a binary32 sinpi (-DKIND=0), cospi (1) or tanpi (2): every one of the 2^32
 * words.  NaN and infinities must give NaN; at the zeros and poles the word must be the one IEEE
 * 754-2019 9.2.1 gives (independently of MPFR):
 *   sinpi(n) = ±0 with the sign of x;  cospi(n + 1/2) = +0;
 *   tanpi(+n) = +0 (n even), -0 (n odd), tanpi(-n) = -tanpi(n);  tanpi(n + 1/2) = +inf (n even),
 *   -inf (n odd).
 * Elsewhere, with p = "cr": MPFR's sinpi/cospi/tanpi rounded to binary32 (nearest-even, with
 * binary32's subnormals), bit for bit; with an integer p: within 2^p ulp (Flocq's ulp: the grid
 * spacing at the exact value, 2^-149 below the normal range) of the double computation below, within
 * 2^-24 ulp of the exact value.
 * With -DLANES=L, the same of the SPMD FN_xL (tests/lanes32.h).
 * With p = "cr", MPFR is called only when a double computation does not settle the rounding (see
 * tests/exhaustive_sinf_cr.c): with r = x mod 2 in [-1, 1] (exact), sinpi(x) = sin(pi r) and
 * cospi(x) = sin(pi (r + 1/2)), each folded into [-1/2, 1/2] exactly, and tanpi = sinpi / cospi, each
 * within 2^-48 relative.
 * Usage: exhaustive_pif p [threads].  Build: see tools/check_c.sh.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"

#ifndef FN
#error "build with -DFN=<function name>"
#endif
#ifndef KIND
#error "build with -DKIND=0 (sinpi), 1 (cospi) or 2 (tanpi)"
#endif

#if KIND == 0
#define MPFR_REF mpfr_sinpi
#elif KIND == 1
#define MPFR_REF mpfr_cospi
#else
#define MPFR_REF mpfr_tanpi
#endif

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

#define NV ((uint64_t)1 << 32)
static uint32_t word_of(uint64_t v) { return (uint32_t)v; }
#include "lanes32.h"

static double ulp32(double v) {
  double a = fabs(v);
  if (a < 0x1p-126) return 0x1p-149;
  int e;
  frexp(a, &e);
  return ldexp(1.0, e - 1 - 23);
}

/* x - 2 round(x/2), in [-1, 1]: exact for a binary32 x. */
static double mod2(double x) { return x - 2 * nearbyint(x / 2); }

/* sin(pi r) for r in [-3/2, 3/2], within 2^-50 relative: the folds into [-1/2, 1/2] are exact. */
static double sinpi_d(double r) {
  if (r > 0.5) r = 1 - r;
  if (r < -0.5) r = -1 - r;
  return sin(0x1.921fb54442d18p+1 * r); /* pi to binary64 */
}

static double ref_d(float x) {
  double r = mod2(x);
#if KIND == 0
  return sinpi_d(r);
#elif KIND == 1
  return sinpi_d(r + 0.5);
#else
  return sinpi_d(r) / sinpi_d(r + 0.5);
#endif
}

/* The binary32 value every value within 2^-20 ulp of r rounds to, if there is one: then r rounds
 * to it too, with the sign of r for a zero.  An infinite r (libm's overflow) is far past binary32's. */
static int settled(double r, float *out) {
  if (isinf(r)) { *out = (float)r; return 1; }
  double m = 0x1p-20 * ulp32(r);
  if ((float)(r - m) != (float)(r + m)) return 0;
  *out = (float)r;
  return 1;
}

/* The IEEE word at a zero or pole of x (finite), or -1 if x is neither. */
static int64_t special(float x) {
  uint32_t sign = u_of(x) & 0x80000000u;
  float a = fabsf(x);
  int integer = floorf(a) == a;
  int half = !integer && floorf(2 * a) == 2 * a;
  /* the parity of n = floor(a); a < 2^24 when it is odd */
  int odd = a < 0x1p24f && ((uint32_t)a & 1);
#if KIND == 0
  if (integer) return sign;
#elif KIND == 1
  if (half) return 0;
#else
  if (integer) return sign ^ (odd ? 0x80000000u : 0);
  /* x = ±(m + 1/2), m = floor(a): n = m for x > 0, n = -m - 1 for x < 0 */
  if (half) return 0x7f800000u | ((odd ^ (sign != 0)) ? 0x80000000u : 0);
#endif
  (void)integer; (void)half; (void)odd; (void)sign;
  return -1;
}

typedef struct { uint64_t lo, hi, n, wrong, special, mpfr; double worst; uint32_t first_wrong, worst_x; } job;
static int cr, P;

static void *run(void *arg) {
  job *j = arg;
  mpfr_set_emin(-148);
  mpfr_set_emax(128);
  mpfr_t x, y;
  mpfr_init2(x, 24);
  mpfr_init2(y, 24);
  evalbuf b = {0};
  for (uint64_t k = j->lo; k < j->hi; k++) {
    uint32_t w = word_of(v_at(k));
    float xf = f_of(w);
    float yf = eval_at(&b, k);
    j->n++;
    if (!isfinite(xf)) { if (!isnan(yf)) j->special++; continue; }
    int64_t s = special(xf);
    if (s >= 0) {
      if (u_of(yf) != (uint32_t)s) { if (!j->special) j->first_wrong = w; j->special++; }
      continue;
    }
    if (cr) {
      float want;
      if (!settled(ref_d(xf), &want)) {
        j->mpfr++;
        mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
        int inex = MPFR_REF(y, x, MPFR_RNDN);
        mpfr_subnormalize(y, inex, MPFR_RNDN);
        want = mpfr_get_flt(y, MPFR_RNDN);
      }
      if (u_of(yf) != u_of(want)) {
        if (!j->wrong) j->first_wrong = w;
        j->wrong++;
      }
    } else {
      double r = ref_d(xf);
      if (!isfinite(yf)) { j->wrong++; j->first_wrong = w; continue; }
      double e = fabs((double)yf - r) / ulp32(r);
      if (e > j->worst) { j->worst = e; j->worst_x = w; }
      if (e > ldexp(1.0, P)) { if (!j->wrong) j->first_wrong = w; j->wrong++; }
    }
  }
  mpfr_clears(x, y, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s p [threads]\n", argv[0]); return 2; }
  cr = strcmp(argv[1], "cr") == 0;
  P = cr ? 0 : atoi(argv[1]);
  int T = argc > 2 ? atoi(argv[2]) : 8;
  int C = 64 * T;
  job *jobs = calloc(C, sizeof *jobs);
  pthread_t *th = calloc(T, sizeof *th);
  uint64_t total = (uint64_t)1 << 32;
  for (int c = 0; c < C; c++) {
    jobs[c].lo = total * c / C;
    jobs[c].hi = total * (c + 1) / C;
  }
  for (int base = 0; base < C; base += T) {
    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, run, &jobs[base + i]);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
  }
  uint64_t n = 0, wrong = 0, sp = 0, mp = 0;
  uint32_t fw = 0, wx = 0;
  double worst = 0;
  for (int c = 0; c < C; c++) {
    n += jobs[c].n;
    mp += jobs[c].mpfr;
    if ((jobs[c].wrong || jobs[c].special) && !wrong && !sp) fw = jobs[c].first_wrong;
    sp += jobs[c].special;
    wrong += jobs[c].wrong;
    if (jobs[c].worst > worst) { worst = jobs[c].worst; wx = jobs[c].worst_x; }
  }
  printf("%llu inputs, %llu wrong specials, %llu %s", (unsigned long long)n,
         (unsigned long long)sp, (unsigned long long)wrong,
         cr ? "not correctly rounded" : "over the bound");
  if (!cr) printf(" (max error %.4f ulp at 0x%08x; bound 2^%d)", worst, wx, P);
  if (wrong || sp) printf(" (first at 0x%08x)", fw);
  if (cr) printf("; %llu through MPFR", (unsigned long long)mp);
  printf("\n");
  return (sp == 0 && wrong == 0) ? 0 : 1;
}
