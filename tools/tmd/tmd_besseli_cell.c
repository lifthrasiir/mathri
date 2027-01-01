/*
 * The table-maker's-dilemma facts behind `mathri_i0f_cr` and `mathri_i1f_cr` (docs/besseli.md), decided
 * with MPFR for every binary32 x in [2^-12, XHI): I0(x) or I1(x) enclosed in [lo, hi] by its power series,
 * every operation rounded down for lo and up for hi. The terms are positive; once one is below 2^-(p+8) of
 * the sum and at most half the one before, those left out are at most twice it, which hi adds.
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * m*F(x) of F(x), m = 2^-47 for x < 8 and 2^-45 from 8 on, and F(x) lies strictly between the points
 * n and n + 1.
 *
 * XHI is the first binary32 whose F(x) is 2^128 or more. I0 is even and I1 is odd: the negative words are
 * those of |x|. Below 2^-12, I0(x) lies in [1, 1 + 2^-24) and I1(x) just above x/2.
 *
 * Each input is first enclosed at 64 bits; only when that enclosure, widened by its margin, meets
 * the grid is it enclosed again at 160 bits, which decides. The 64-bit enclosure holds the 160-bit
 * one and its margin is not smaller, so the output is that of the 160-bit test alone.
 *
 *   cc -O2 -o tmd_besseli_cell tools/tmd/tmd_besseli_cell.c -lmpfr -lgmp -lm -lpthread
 *   ./tmd_besseli_cell i0 | diff - <(sed -n '/^-- BEGIN i0fCellNear/,/^-- END i0fCellNear/p' Mathri/Special/BesselI/F32/CR/TMD.lean)
 *
 * and likewise with i1. NTHREADS sets the threads (default 10). Progress goes to stderr every 30 s.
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
#define CHUNK (1u << 16)
#define NCH ((whi - wlo + CHUNK - 1) / CHUNK)

typedef struct { const char *name; uint32_t lo, hi; unsigned nu; } func;
static const func funcs[] = {
  {"i0", 0x39800000u, 0x42b7cd32u, 0},
  {"i1", 0x39800000u, 0x42b7d002u, 1},
};
static uint32_t wlo, whi;
static unsigned nu;
/* I_nu(x), x > 0, rounded down or up; z and t are scratch of the precision of r. */
static void bessel(mpfr_t r, const mpfr_t x, mpfr_t z, mpfr_t t, mpfr_rnd_t d) {
  mpfr_sqr(z, x, d);
  mpfr_div_2ui(z, z, 2, d);
  if (nu) mpfr_div_2ui(t, x, 1, d); else mpfr_set_ui(t, 1, d);
  mpfr_set(r, t, d);
  for (unsigned long k = 1;; k++) {
    mpfr_mul(t, t, z, d);
    mpfr_div_ui(t, t, k * (k + nu), d);
    mpfr_add(r, r, t, d);
    /* the next terms at most halve: z <= 91.91^2/4 < 2112 <= (k + 1)^2/2 from k = 64 on, and for a
     * smaller z the ratio z/(k + 1)^2 is compared itself */
    if (mpfr_get_exp(t) < mpfr_get_exp(r) - (mpfr_exp_t)mpfr_get_prec(r) - 8 &&
        mpfr_cmp_ui(z, (k + 1) * (k + 1) / 2) <= 0) break;
  }
  if (d == MPFR_RNDU) { mpfr_mul_2ui(t, t, 1, d); mpfr_add(r, r, t, d); }
}

typedef struct { uint32_t x, y; } entry;

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  float w1 = nextafterf(w, 2 * w + 1);
  mpfr_set_prec(t, 64);
  mpfr_set_flt(t, w, MPFR_RNDN);
  mpfr_add_d(t, t, (double)w1, MPFR_RNDN); /* exact: two binary32 values of one binade or two */
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

/* Whether [lo - b, hi + b], b = 2^-marg·hi, lies strictly inside one cell n (returned in *n).
 * lo, hi are overwritten; g is scratch of the precision of lo. */
static int inside(mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t, long marg, uint32_t *n) {
  int on1, on2;
  mpfr_mul_2si(b, hi, -marg, MPFR_RNDU);
  mpfr_sub(lo, lo, b, MPFR_RNDD);
  mpfr_add(hi, hi, b, MPFR_RNDU);
  *n = idx25(lo, t, &on1);
  return idx25(hi, t, &on2) == *n && !on1 && !on2;
}

static uint32_t next_chunk = 0, done = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t, lo1, hi1, b1, z, s, z1, s1;
  mpfr_init2(x, 24);
  mpfr_init2(t, 64);
  mpfr_inits2(64, lo, hi, b, z, s, (mpfr_ptr)0);
  mpfr_inits2(160, lo1, hi1, b1, z1, s1, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= NCH) break;
    uint32_t c = wlo + ci * CHUNK, e = c + CHUNK < whi ? c + CHUNK : whi;
    for (uint32_t u = c; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      uint32_t n;
      const long marg = u < 0x41000000u ? 47 : 45;
      bessel(lo, x, z, s, MPFR_RNDD);
      bessel(hi, x, z, s, MPFR_RNDU);
      if (inside(lo, hi, b, t, marg, &n)) continue;
      bessel(lo1, x, z1, s1, MPFR_RNDD);
      bessel(hi1, x, z1, s1, MPFR_RNDU);
      int on1, on2;
      n = idx25(lo1, t, &on1);
      if (idx25(hi1, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
      }
      uint32_t n2;
      if (!inside(lo1, hi1, b1, t, marg, &n2)) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = n; nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
    pthread_mutex_lock(&mu);
    done++;
    pthread_mutex_unlock(&mu);
  }
  mpfr_clears(x, lo, hi, b, t, lo1, hi1, b1, z, s, z1, s1, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  const func *g = 0;
  for (int i = 0; argc == 2 && i < 2; i++) if (!strcmp(argv[1], funcs[i].name)) g = &funcs[i];
  if (!g) { fprintf(stderr, "usage: tmd_besseli_cell i0|i1\n"); return 2; }
  wlo = g->lo; whi = g->hi; nu = g->nu;
  int nt = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : 10;
  if (nt < 1 || nt > 256) nt = 10;
  pthread_t th[256];
  time_t t0 = time(0);
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t d = done; int nf = nfound;
    pthread_mutex_unlock(&mu);
    if (d >= NCH) break;
    struct timespec ts = {1, 0};
    nanosleep(&ts, 0);
    time_t now = time(0);
    if ((now - t0) % 30 == 0)
      fprintf(stderr, "%u/%u chunks, %d listed, %lds\n", d, (unsigned)NCH, nf, (long)(now - t0));
  }
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN %sfCellNear\n", g->name);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %sfCellNear\n", g->name);
  fprintf(stderr, "done: %d listed, %lds\n", nfound, (long)(time(0) - t0));
  return 0;
}
