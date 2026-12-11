/* Exhaustive check of a binary32 sinpi (-DKIND=0), cospi (1) or tanpi (2): every one of the 2^32
 * words.  NaN and infinities must give NaN; at the zeros and poles the word must be the one IEEE
 * 754-2019 9.2.1 gives (independently of MPFR):
 *   sinpi(n) = ±0 with the sign of x;  cospi(n + 1/2) = +0;
 *   tanpi(+n) = +0 (n even), -0 (n odd), tanpi(-n) = -tanpi(n);  tanpi(n + 1/2) = +inf (n even),
 *   -inf (n odd).
 * Elsewhere, against the function's table (tests/reftab.h, -DREFTAB=\"sinpif\" and so on, in the
 * directory $MATHRI_REFTAB, made with MPFR): RN(f(x)) and the side of f(x).  With p = "cr", the
 * result must be RN bit for bit; with an integer p, within 2^p ulp (Flocq's ulp: the grid spacing at
 * the exact value, 2^-149 below the normal range), which RN and the side tell to within half an ulp:
 * a word they do not place on one side of 2^p counts as undecided and fails the run.
 * With -DLANES=L, the same of the SPMD FN_xL (tests/lanes32.h).
 * Usage: exhaustive_pif p [threads].  Build: see tools/check_c.py.
 */
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"
#include "reftab.h"

#ifndef REFTAB
#error "build with -DREFTAB=<the table name, quoted>"
#endif
static reftab tab;

#ifndef FN
#error "build with -DFN=<function name>"
#endif
#ifndef KIND
#error "build with -DKIND=0 (sinpi), 1 (cospi) or 2 (tanpi)"
#endif

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

#define NV ((uint64_t)1 << 32)
static uint32_t word_of(uint64_t v) { return (uint32_t)v; }
#include "lanes32.h"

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

typedef struct { uint64_t lo, hi, n, wrong, special, undecided; double worst; uint32_t first_wrong, worst_x; } job;
static int cr, P;

static void *run(void *arg) {
  job *j = arg;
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
    float rn;
    int side;
    if (!reftab_get(&tab, xf, &rn, &side)) { j->undecided++; continue; }
    if (cr) {
      if (u_of(yf) != u_of(rn)) {
        if (!j->wrong) j->first_wrong = w;
        j->wrong++;
      }
    } else {
      double e;
      int v = reftab_within(rn, side, yf, P, &e);
      if (v == 0) j->undecided++;
      if (e > j->worst) { j->worst = e; j->worst_x = w; }
      if (v < 0) { if (!j->wrong) j->first_wrong = w; j->wrong++; }
    }
  }
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s p [threads]\n", argv[0]); return 2; }
  cr = strcmp(argv[1], "cr") == 0;
  P = cr ? 0 : atoi(argv[1]);
  int T = argc > 2 ? atoi(argv[2]) : 8;
  reftab_load(&tab, REFTAB);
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
  uint64_t n = 0, wrong = 0, sp = 0, und = 0;
  uint32_t fw = 0, wx = 0;
  double worst = 0;
  for (int c = 0; c < C; c++) {
    n += jobs[c].n;
    und += jobs[c].undecided;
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
  printf("; %llu undecided by the table %s (MPFR %s)\n", (unsigned long long)und, REFTAB,
         tab.h.mpfr);
  return (sp == 0 && wrong == 0 && und == 0) ? 0 : 1;
}
