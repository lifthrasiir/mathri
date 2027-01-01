/*
 * The table-maker's-dilemma facts behind `mathri_sechf_cr`, `mathri_cschf_cr` and `mathri_cothf_cr`
 * (docs/sechf.md), decided with MPFR for every binary32 x in [XLO, XHI): 1/cosh(x), 1/sinh(x) or
 * 1/tanh(x) enclosed in [lo, hi] by MPFR's cosh, sinh or tanh and a division, both rounded outwards.
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * 2^-M*F(x) of F(x), and F(x) lies strictly between the points n and n + 1.
 *
 *   sech  [2^-13, 105)   below, F(x) lies in (1 - 2^-25, 1]; above, in (0, 2^-150)
 *   csch  [2^-26, 105)   below, F(x) is close to 1/x; above, in (0, 2^-150)
 *   coth  [2^-26, 9)     below, F(x) is close to 1/x; above, in (1, 1 + 2^-24)
 *
 * csch and coth are odd, sech is even: the negative words are those of |x|.
 *
 * Each input is first enclosed at 64 bits; only when that enclosure, widened by its margin, meets
 * the grid is it enclosed again at 160 bits, which decides. The 64-bit enclosure holds the 160-bit
 * one and its margin is not smaller, so the output is that of the 160-bit test alone.
 *
 *   cc -O2 -o tmd_sechf_cell tools/tmd/tmd_sechf_cell.c -lmpfr -lgmp -lm -lpthread
 *   ./tmd_sechf_cell sech 50 | diff - <(sed -n '/^-- BEGIN sechfCellNear/,/^-- END sechfCellNear/p' Mathri/Special/Sech/F32/CR/TMD.lean)
 *
 * and likewise with csch and coth. NTHREADS sets the threads (default 10). Progress goes to stderr
 * every 30 s.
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

typedef int (*mfn)(mpfr_t, const mpfr_t, mpfr_rnd_t);
typedef struct { const char *name; uint32_t lo, hi; mfn f; } func;
static const func funcs[] = {
  {"sech", 0x39000000u, 0x42d20000u, mpfr_cosh},
  {"csch", 0x32800000u, 0x42d20000u, mpfr_sinh},
  {"coth", 0x32800000u, 0x41100000u, mpfr_tanh},
};
static uint32_t wlo, whi;
static mfn fn;
/* 1/fn(x), rounded down or up: fn(x) > 0 is rounded the other way. */
static void recip(mpfr_t r, const mpfr_t x, mpfr_rnd_t d) {
  fn(r, x, d == MPFR_RNDD ? MPFR_RNDU : MPFR_RNDD);
  mpfr_ui_div(r, 1, r, d);
}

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
    uint32_t c = wlo + ci * CHUNK, e = c + CHUNK < whi ? c + CHUNK : whi;
    for (uint32_t u = c; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      uint32_t n;
      recip(lo, x, MPFR_RNDD);
      recip(hi, x, MPFR_RNDU);
      if (inside(lo, hi, b, t, &n)) continue;
      recip(lo1, x, MPFR_RNDD);
      recip(hi1, x, MPFR_RNDU);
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
  const func *g = 0;
  for (int i = 0; argc == 3 && i < 3; i++) if (!strcmp(argv[1], funcs[i].name)) g = &funcs[i];
  if (!g) { fprintf(stderr, "usage: tmd_sechf_cell sech|csch|coth M\n"); return 2; }
  wlo = g->lo; whi = g->hi; fn = g->f;
  marg = strtol(argv[2], 0, 10);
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
