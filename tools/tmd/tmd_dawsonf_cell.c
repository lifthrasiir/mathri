/*
 * The table-maker's-dilemma fact behind `mathri_dawsonf_cr` (docs/dawsonf.md), decided with MPFR for
 * every finite binary32 x ≥ 2^-13 (F is odd; below, F(x) lies in the cell below x) but the
 * powers of two from 2^24 on: there F(x) = 1/(2x)·(1 + 1/(2x²) + …) lies above the grid point 1/(2x)
 * by less than any margin, which a proof settles (`Mathri.Special.Dawson.cell_pow`).
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within 2^-M·F(x)
 * of F(x) = e^(-x²)·∫₀ˣ e^(t²) dt, and F(x) lies strictly between the points n and n + 1. The words:
 * WLO .. 0x7f7fffff.
 *
 * Each input is first enclosed at 64 bits, every operation in MPFR:
 *  - x < 12: the Taylor polynomial of F at the centre c of a block of 2^9 neighbouring words, its
 *    coefficients from F(c) = e^(-c²)·Σ_k c^(2k+1)/(k!(2k+1)) at 600 bits and the recurrence of
 *    F' = 1 - 2x·F. As F(z) = z·∫₀¹ e^(z²(s²-1)) ds, |F(z)| ≤ (c + 1)·e for |z - c| ≤ 1, and Cauchy's
 *    estimate bounds the remainder from the degree n on by (c + 1)·e·|h|^n/(1 - |h|); n is taken so
 *    that this is below 2^-64·F.
 *  - x ≥ 12: A(x) = Σ_(k ≤ 20) (2k-1)!!/(2^(k+1)·x^(2k+1)). |A - F| ≤ 2^-80·F on [12, ∞), as
 *    |A' - 1 + 2x·A| = 41·39!!/2^21/x^42 < 2^-87 there, 2^-82/(2x) is a barrier for the equation
 *    of A - F, and |A - F| is below it at 12, which `main` checks.
 * 2^-57·F(x) covers that and the roundings (fewer than 70 operations at 64 bits, with sums of the
 * moduli below 4·F). Only when [F - (2^-M + 2^-57)·F, F + (2^-M + 2^-57)·F] meets the grid is F(x)
 * enclosed again, by the series at 600 bits, within 2^-300·F (or, for x ≥ 12, by A at 400 bits,
 * within 2^-79·F), which decides. The first word of every block is also enclosed this way, and the
 * two are compared.
 *
 *   cc -O2 -o tmd_dawsonf_cell tools/tmd/tmd_dawsonf_cell.c -lmpfr -lgmp -lpthread -lm
 *   ./tmd_dawsonf_cell 49 | diff - <(sed -n '/^-- BEGIN dawsonfCellNear/,/^-- END dawsonfCellNear/p' Mathri/Special/Dawson/F32/CR/TMD.lean)
 *
 * NTHREADS sets the threads (default 4). Progress goes to stderr every 30 s.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXE 65536
#define WLO 0x39000000u /* 2^-13 */
#define WHI 0x7f800000u /* +inf */
#define BLK 512u
#define CHUNK (1u << 18)
#define NMAX 24

typedef struct { uint32_t x, y; } entry;
static long marg = 0;

static float f32(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

/* The index n of the greatest point of the 25-bit grid at or below v > 0, *on set when v is it. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  double m; /* the midpoint above w, exact */
  if (u == 0x7f7fffffu) m = 0x1.ffffffp127;
  else m = ((double)w + (double)f32(u + 1)) / 2;
  (void)t;
  int c = mpfr_cmp_d(v, m);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

/* F(x) in [lo, hi]. */
static void encl(mpfr_t lo, mpfr_t hi, float xf) {
  mpfr_t x, x2, a, p, q;
  mpfr_init2(x, 24); mpfr_init2(x2, 48);
  mpfr_inits2(600, a, p, q, (mpfr_ptr)0);
  mpfr_set_flt(x, xf, MPFR_RNDN);
  if (mpfr_sqr(x2, x, MPFR_RNDN) != 0) { fprintf(stderr, "x^2 inexact\n"); exit(1); }
  if (xf < 12) { /* positive terms: the relative error is a few hundred units of 2^-600 */
    mpfr_set(p, x, MPFR_RNDN); mpfr_set_ui(a, 0, MPFR_RNDN); /* x^(2k+1)/k!, the sum */
    for (int k = 0;; k++) {
      mpfr_div_ui(q, p, 2 * k + 1, MPFR_RNDN);
      mpfr_add(a, a, q, MPFR_RNDN);
      if (k > 300 && mpfr_get_exp(q) < mpfr_get_exp(a) - 400) break;
      if (mpfr_get_exp(q) < mpfr_get_exp(a) - 400 && xf < 1) break;
      mpfr_mul(p, p, x2, MPFR_RNDN); mpfr_div_ui(p, p, k + 1, MPFR_RNDN);
    }
    mpfr_neg(p, x2, MPFR_RNDN); mpfr_exp(p, p, MPFR_RNDN); mpfr_mul(a, a, p, MPFR_RNDN);
    mpfr_mul_2si(q, a, -300, MPFR_RNDU);
  } else {
    mpfr_ui_div(p, 1, x, MPFR_RNDN); mpfr_div_2ui(p, p, 1, MPFR_RNDN); mpfr_set_ui(a, 0, MPFR_RNDN);
    for (int k = 0; k <= 20; k++) {
      mpfr_add(a, a, p, MPFR_RNDN);
      mpfr_mul_ui(p, p, 2 * k + 1, MPFR_RNDN); mpfr_div(p, p, x2, MPFR_RNDN); mpfr_div_2ui(p, p, 1, MPFR_RNDN);
    }
    mpfr_mul_2si(q, a, -79, MPFR_RNDU);
  }
  mpfr_sub(lo, a, q, MPFR_RNDD); mpfr_add(hi, a, q, MPFR_RNDU);
  mpfr_clears(x, x2, a, p, q, (mpfr_ptr)0);
}

static uint64_t next_v, NALL, done;
static long escal = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

/* The exact decision for one word. */
static void decide(uint32_t u) {
  mpfr_t lo, hi, b;
  int on1, on2;
  mpfr_inits2(400, lo, hi, b, (mpfr_ptr)0);
  encl(lo, hi, f32(u));
  uint32_t n = idx25(lo, b, &on1);
  if (idx25(hi, b, &on2) != n || on1 || on2) { fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1); }
  mpfr_mul_2si(b, hi, -marg, MPFR_RNDU);
  mpfr_sub(lo, lo, b, MPFR_RNDD);
  mpfr_add(hi, hi, b, MPFR_RNDU);
  uint32_t n1 = idx25(lo, b, &on1), n2 = idx25(hi, b, &on2);
  pthread_mutex_lock(&mu);
  escal++;
  if (n1 != n || n2 != n || on1 || on2) {
    if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
    found[nfound].x = u; found[nfound].y = n; nfound++;
  }
  pthread_mutex_unlock(&mu);
  mpfr_clears(lo, hi, b, (mpfr_ptr)0);
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t a[NMAX + 2], C[NMAX + 2], c, x, h, f, lo, hi, w, t, mu1, mu2, r, l1, h1;
  for (int i = 0; i < NMAX + 2; i++) { mpfr_init2(a[i], 320); mpfr_init2(C[i], 64); }
  mpfr_init2(x, 24); mpfr_init2(c, 25); mpfr_init2(h, 26); mpfr_init2(w, 320);
  mpfr_inits2(64, f, lo, hi, t, mu1, mu2, r, (mpfr_ptr)0);
  mpfr_inits2(400, l1, h1, (mpfr_ptr)0);
  mpfr_set_ui_2exp(t, 1, -marg, MPFR_RNDN); mpfr_set_ui_2exp(f, 1, -57, MPFR_RNDN);
  mpfr_add(t, t, f, MPFR_RNDU);
  mpfr_ui_sub(mu1, 1, t, MPFR_RNDD); mpfr_add_ui(mu2, t, 1, MPFR_RNDU);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint64_t s = next_v; next_v += CHUNK;
    pthread_mutex_unlock(&mu);
    if (s >= NALL) break;
    uint64_t e = s + CHUNK < NALL ? s + CHUNK : NALL;
    for (uint64_t bs = s; bs < e; bs += BLK) {
      uint64_t be = bs + BLK < e ? bs + BLK : e;
      uint32_t base = WLO + (uint32_t)bs;
      float x0 = f32(base);
      int tay = x0 < 12, n = 0;
      if (tay) {
        /* the centre: the word in the middle; the radius: one step more than half the block */
        float cf = f32(base + BLK / 2);
        double q = fabs((double)cf - (double)x0) * 1.01;
        /* log2 of (c + 1)·e/F(c), as F(c) ≥ c/(1 + 2c²) */
        double lg = log2((cf + 1.0) * 2.72 * (1 + 2.0 * cf * cf) / cf);
        n = 1;
        while (lg + n * log2(q) + 1 > -64) n++;
        if (n > NMAX || q > 0.4) { fprintf(stderr, "degree at 0x%08x\n", base); exit(1); }
        mpfr_set_flt(c, cf, MPFR_RNDN);
        encl(l1, h1, cf); mpfr_set(a[0], l1, MPFR_RNDN); /* within 2^-298 */
        /* a1 = 1 - 2c·a0; (j+2)·a_(j+2) = -2c·a_(j+1) - 2·a_j */
        mpfr_mul(a[1], a[0], c, MPFR_RNDN); mpfr_mul_2ui(a[1], a[1], 1, MPFR_RNDN); mpfr_ui_sub(a[1], 1, a[1], MPFR_RNDN);
        for (int j = 0; j + 2 <= n; j++) {
          mpfr_mul(a[j + 2], a[j + 1], c, MPFR_RNDN); mpfr_add(a[j + 2], a[j + 2], a[j], MPFR_RNDN);
          mpfr_mul_si(a[j + 2], a[j + 2], -2, MPFR_RNDN); mpfr_div_ui(a[j + 2], a[j + 2], j + 2, MPFR_RNDN);
        }
        for (int j = 0; j < n; j++) mpfr_set(C[j], a[j], MPFR_RNDN);
      } else {
        /* the terms needed at the block's least x */
        double z = 1 / (2 * (double)x0 * (double)x0), tm = 1;
        n = 0;
        while (tm > 0x1p-68 && n < 21) { n++; tm *= (2 * n - 1) * z; }
      }
      for (uint64_t v = bs; v < be; v++) {
        uint32_t u = base + (uint32_t)(v - bs);
        float xf = f32(u);
        mpfr_set_flt(x, xf, MPFR_RNDN);
        if (tay) {
          if (mpfr_sub(h, x, c, MPFR_RNDN) != 0) { fprintf(stderr, "h inexact\n"); exit(1); }
          mpfr_set(f, C[n - 1], MPFR_RNDN);
          for (int j = n - 2; j >= 0; j--) { mpfr_mul(f, f, h, MPFR_RNDN); mpfr_add(f, f, C[j], MPFR_RNDN); }
        } else {
          mpfr_ui_div(r, 1, x, MPFR_RNDN); mpfr_div_2ui(r, r, 1, MPFR_RNDN);
          if (n > 1) {
            mpfr_sqr(t, x, MPFR_RNDN); mpfr_ui_div(t, 1, t, MPFR_RNDN); mpfr_div_2ui(t, t, 1, MPFR_RNDN);
            mpfr_set_ui(f, 1, MPFR_RNDN);
            for (int j = n - 1; j >= 1; j--) { /* 1 + (2j-1)·t·f */
              mpfr_mul(f, f, t, MPFR_RNDN); mpfr_mul_ui(f, f, 2 * j - 1, MPFR_RNDN); mpfr_add_ui(f, f, 1, MPFR_RNDN);
            }
            mpfr_mul(f, f, r, MPFR_RNDN);
          } else mpfr_set(f, r, MPFR_RNDN);
        }
        if (v == bs) { /* the check of the 64-bit value */
          encl(l1, h1, xf);
          mpfr_sub(l1, l1, f, MPFR_RNDN); mpfr_div(l1, l1, f, MPFR_RNDN);
          mpfr_sub(h1, h1, f, MPFR_RNDN); mpfr_div(h1, h1, f, MPFR_RNDN);
          if (fabs(mpfr_get_d(l1, MPFR_RNDN)) > 0x1p-58 || fabs(mpfr_get_d(h1, MPFR_RNDN)) > 0x1p-58) {
            fprintf(stderr, "64-bit value off at 0x%08x by %g\n", u, mpfr_get_d(l1, MPFR_RNDN)); exit(1);
          }
        }
        if (u >= 0x4b800000u && (u & 0x7fffffu) == 0) continue; /* 2^k, k ≥ 24 */
        mpfr_mul(lo, f, mu1, MPFR_RNDD); mpfr_mul(hi, f, mu2, MPFR_RNDU);
        int on1, on2;
        uint32_t n1 = idx25(lo, t, &on1), n2 = idx25(hi, t, &on2);
        if (n1 != n2 || on1 || on2) decide(u);
      }
    }
    pthread_mutex_lock(&mu); done += e - s; pthread_mutex_unlock(&mu);
  }
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: tmd_dawsonf_cell M [LIMIT]\n"); return 2; }
  marg = strtol(argv[1], 0, 10);
  int nt = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : 4;
  if (nt < 1 || nt > 256) nt = 4;
  { /* |A - F| at 12, against 2^-82/(2·12), about 2^-82·F */
    mpfr_t lo, hi, x2, p, a, s;
    mpfr_inits2(600, lo, hi, x2, p, a, s, (mpfr_ptr)0);
    encl(lo, hi, f32(0x413fffff)); /* the series, below 12 */
    float xf = f32(0x413fffff);
    mpfr_set_flt(x2, xf, MPFR_RNDN); mpfr_ui_div(p, 1, x2, MPFR_RNDN); mpfr_div_2ui(p, p, 1, MPFR_RNDN);
    mpfr_sqr(x2, x2, MPFR_RNDN); mpfr_set_ui(a, 0, MPFR_RNDN);
    for (int k = 0; k <= 20; k++) {
      mpfr_add(a, a, p, MPFR_RNDN);
      mpfr_mul_ui(p, p, 2 * k + 1, MPFR_RNDN); mpfr_div(p, p, x2, MPFR_RNDN); mpfr_div_2ui(p, p, 1, MPFR_RNDN);
    }
    mpfr_sub(s, a, lo, MPFR_RNDN); mpfr_div(s, s, lo, MPFR_RNDN);
    fprintf(stderr, "A - F, relative, at %a: %g (2^-83 = %g)\n", (double)xf, mpfr_get_d(s, MPFR_RNDN), 0x1p-83);
    if (fabs(mpfr_get_d(s, MPFR_RNDN)) > 0x1p-83) { fprintf(stderr, "the expansion at 12 is off\n"); return 1; }
    mpfr_clears(lo, hi, x2, p, a, s, (mpfr_ptr)0);
  }
  NALL = (uint64_t)(WHI - WLO);
  if (argc > 2) { next_v = NALL / 4 * atoi(argv[2]); NALL = next_v + (1u << 22); }
  pthread_t th[256];
  uint64_t all = NALL - next_v;
  time_t t0 = time(0);
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint64_t d = done; int nf = nfound;
    pthread_mutex_unlock(&mu);
    if (d >= all) break;
    struct timespec ts = {1, 0};
    nanosleep(&ts, 0);
    time_t now = time(0);
    if ((now - t0) % 30 == 0)
      fprintf(stderr, "%llu/%llu inputs, %d listed, %lds\n", (unsigned long long)d, (unsigned long long)all, nf, (long)(now - t0));
  }
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN dawsonfCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END dawsonfCellNear\n");
  fprintf(stderr, "done: %llu inputs, %d listed, %ld decided at 400 bits, %lds\n", (unsigned long long)all, nfound, escal, (long)(time(0) - t0));
  return 0;
}
