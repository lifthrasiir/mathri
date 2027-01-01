/*
 * The table-maker's-dilemma fact behind `mathri_exp10m1f_cr` (docs/exp10m1f.md), decided with MPFR
 * for every binary32 x in [-8, XHI) but 0 and the integers 1 … 7 (where 10^x - 1 is exact):
 * f(x) = 10^x - 1 = expm1(x·log 10) enclosed in [lo, hi], from log 10 enclosed at 192 bits, the
 * product rounded outward and expm1 (increasing) rounded down for lo and up for hi at 160 bits.
 * (MPFR's exp10m1 is ten times slower near 0.)
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * 2^-M·|f(x)| of |f(x)|, and |f(x)| lies strictly between the points n and n + 1. M is MS for
 * |x| < 2^-6 and M otherwise.
 * XHI = 0x1.344136p5 (word 0x421a209b), the least binary32 whose f(x) exceeds the largest
 * binary32.
 *
 *   cc -O2 -o tmd_exp10m1f_cell tools/tmd/tmd_exp10m1f_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_exp10m1f_cell 49 51 | diff - <(sed -n '/^-- BEGIN exp10m1fCellNear/,/^-- END exp10m1fCellNear/p' Mathri/Exp10m1/F32/CR/TMD.lean)
 *
 * With a third argument S, stderr gets, for every x with a grid point within 2^-S·|f(x)|, the
 * word and -log2 of the relative distance (a histogram to choose M).
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NT 10
#define MAXE 65536
#define WHI 0x421a209bu  /* the positive words 1 .. WHI - 1 */
#define WLO 0xc1000000u  /* -8: the negative words 0x80000001 .. WLO */
#define CHUNK (1u << 16)
#define NPOS ((WHI + CHUNK - 1) / CHUNK)
#define NNEG (((WLO - 0x80000000u) + CHUNK) / CHUNK)

typedef struct { uint32_t x, y; } entry;

static long marg = 0, msmall = 0, smarg = 0;

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  float w1 = nextafterf(w, 2 * w + 1);
  mpfr_set_flt(t, w, MPFR_RNDN);
  mpfr_add_d(t, t, (double)w1, MPFR_RNDN);
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t, g, l10d, l10u, ta;
  mpfr_inits2(160, x, lo, hi, b, t, g, ta, (mpfr_ptr)0);
  mpfr_inits2(192, l10d, l10u, (mpfr_ptr)0);
  mpfr_set_ui(l10d, 10, MPFR_RNDN);
  mpfr_log(l10d, l10d, MPFR_RNDD);
  mpfr_set_ui(l10u, 10, MPFR_RNDN);
  mpfr_log(l10u, l10u, MPFR_RNDU);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= NPOS + NNEG) break;
    uint32_t c, e;
    if (ci < NPOS) {
      c = ci * CHUNK; e = c + CHUNK < WHI ? c + CHUNK : WHI;
      if (c == 0) c = 1;
    } else {
      c = 0x80000000u + (ci - NPOS) * CHUNK; e = c + CHUNK <= WLO ? c + CHUNK : WLO + 1;
      if (c == 0x80000000u) c++;
    }
    for (uint32_t u = c; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      if (xf == 1.0f || xf == 2.0f || xf == 3.0f || xf == 4.0f || xf == 5.0f || xf == 6.0f ||
          xf == 7.0f) continue;
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      /* x·log 10 in [ta, t], then f(x) in [lo, hi] */
      if (xf > 0) {
        mpfr_mul(ta, x, l10d, MPFR_RNDD);
        mpfr_mul(t, x, l10u, MPFR_RNDU);
      } else {
        mpfr_mul(ta, x, l10u, MPFR_RNDD);
        mpfr_mul(t, x, l10d, MPFR_RNDU);
      }
      mpfr_expm1(lo, ta, MPFR_RNDD);
      mpfr_expm1(hi, t, MPFR_RNDU);
      if (xf < 0) { mpfr_neg(t, lo, MPFR_RNDN); mpfr_neg(lo, hi, MPFR_RNDN); mpfr_set(hi, t, MPFR_RNDN); }
      int on1, on2, on3, on4;
      uint32_t n = idx25(lo, t, &on1);
      if (idx25(hi, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
      }
      if (smarg) {
        /* the distance to the nearer end of the cell, relative */
        mpfr_mul_2si(b, hi, -smarg, MPFR_RNDU);
        mpfr_sub(g, lo, b, MPFR_RNDD);
        mpfr_add(b, hi, b, MPFR_RNDU);
        int o1, o2;
        if (idx25(g, t, &o1) != n || o1 || idx25(b, t, &o2) != n || o2) {
          /* bisect the exponent */
          double d = smarg;
          for (double k = smarg; k < 90; k += 0.25) {
            mpfr_mul_2si(b, hi, 0, MPFR_RNDU);
            mpfr_set_d(t, exp2(-k), MPFR_RNDN);
            mpfr_mul(b, hi, t, MPFR_RNDU);
            mpfr_sub(g, lo, b, MPFR_RNDD);
            mpfr_add(b, hi, b, MPFR_RNDU);
            if (idx25(g, t, &o1) == n && !o1 && idx25(b, t, &o2) == n && !o2) { d = k; break; }
            d = k + 0.25;
          }
          fprintf(stderr, "0x%08x %.2f\n", u, d);
        }
      }
      mpfr_mul_2si(b, hi, (u & 0x7fffffffu) < 0x3c800000u ? -msmall : -marg, MPFR_RNDU);
      mpfr_sub(lo, lo, b, MPFR_RNDD);
      mpfr_add(hi, hi, b, MPFR_RNDU);
      if (idx25(lo, t, &on3) != n || on3 || idx25(hi, t, &on4) != n || on4) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = n; nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
  }
  mpfr_clears(x, lo, hi, b, t, g, ta, l10d, l10u, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc < 3 || argc > 4) {
    fprintf(stderr, "usage: tmd_exp10m1f_cell M MS [S]\n"); return 2;
  }
  marg = strtol(argv[1], 0, 10);
  msmall = strtol(argv[2], 0, 10);
  if (argc == 4) smarg = strtol(argv[3], 0, 10);
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN exp10m1fCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END exp10m1fCellNear\n");
  return 0;
}
