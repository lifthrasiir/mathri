/*
 * The table-maker's-dilemma fact behind `mathri_rerff_cr` (docs/rerf.md), decided with MPFR for every
 * positive binary32 x in [XLO, XHI): 1/erf(x) enclosed in [lo, hi] through MPFR's erf rounded up and down.
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * 2^-M/erf(x) of 1/erf(x), and 1/erf(x) lies strictly between the points n and n + 1.
 * XLO = 0x001c5bf9: below it 1/erf(x) > 2^128 (`Mathri.Special.Rerf.rerf_big`).
 * XHI = 0x40780000 (31/8), itself left out: from there on, 1 < 1/erf(x) < 1 + 2^-24.
 * 1/erf is odd: the negative words are those of |x|.
 *
 * Each input is first enclosed at 64 bits; only when that enclosure, widened by its margin, meets
 * the grid is it enclosed again at 160 bits, which decides. The 64-bit enclosure holds the 160-bit
 * one and its margin is not smaller, so the output is that of the 160-bit test alone.
 *
 *   cc -O2 -o tmd_rerff_cell tools/tmd/tmd_rerff_cell.c -lmpfr -lgmp -lpthread -lm
 *   ./tmd_rerff_cell 49 | diff - <(sed -n '/^-- BEGIN rerffCellNear/,/^-- END rerffCellNear/p' Mathri/Special/Rerf/F32/CR/TMD.lean)
 *
 * NTHREADS sets the threads (default 10). Progress goes to stderr every 30 s.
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
#define WLO 0x001c5bf9u /* the positive words WLO .. WHI - 1 */
#define WHI 0x40780000u
#define CHUNK (1u << 16)
#define NCH ((WHI + CHUNK - 1) / CHUNK)

typedef struct { uint32_t x, y; } entry;

static long marg = 0;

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

/* Whether [lo - b, hi + b], b = 2^-M·hi, lies strictly inside one cell n (returned in *n).
 * lo, hi are overwritten; g is scratch of the precision of lo. */
static int inside(mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t, uint32_t *n) {
  int on1, on2;
  mpfr_mul_2si(b, hi, -marg, MPFR_RNDU);
  mpfr_sub(lo, lo, b, MPFR_RNDD);
  mpfr_add(hi, hi, b, MPFR_RNDU);
  *n = idx25(lo, t, &on1);
  return idx25(hi, t, &on2) == *n && !on1 && !on2;
}

/* 1/erf(x) in [lo, hi]. */
static void rerf(mpfr_t lo, mpfr_t hi, mpfr_t x) {
  mpfr_erf(hi, x, MPFR_RNDU);
  mpfr_ui_div(lo, 1, hi, MPFR_RNDD);
  mpfr_erf(hi, x, MPFR_RNDD);
  mpfr_ui_div(hi, 1, hi, MPFR_RNDU);
}

static uint32_t next_chunk = 0, done = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t, lo1, hi1, b1;
  mpfr_init2(x, 24);
  mpfr_init2(t, 64);
  mpfr_inits2(64, lo, hi, b, (mpfr_ptr)0);
  mpfr_inits2(160, lo1, hi1, b1, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= NCH) break;
    uint32_t c = ci * CHUNK, e = c + CHUNK < WHI ? c + CHUNK : WHI;
    if (c < WLO) c = WLO;
    for (uint32_t u = c; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      uint32_t n;
      rerf(lo, hi, x);
      if (inside(lo, hi, b, t, &n)) continue;
      rerf(lo1, hi1, x);
      int on1, on2;
      n = idx25(lo1, t, &on1);
      if (idx25(hi1, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
      }
      uint32_t n2;
      if (!inside(lo1, hi1, b1, t, &n2)) {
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
  mpfr_clears(x, lo, hi, b, t, lo1, hi1, b1, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: tmd_rerff_cell M\n"); return 2; }
  marg = strtol(argv[1], 0, 10);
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
  printf("-- BEGIN rerffCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END rerffCellNear\n");
  fprintf(stderr, "done: %d listed, %lds\n", nfound, (long)(time(0) - t0));
  return 0;
}
