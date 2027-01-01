/*
 * The table-maker's-dilemma fact behind `mathri_erfcf_cr` (docs/erfcf.md), decided with MPFR for every
 * binary32 x with 2^-26 ≤ |x|, -0x1.f64p1 < x < 0x1.42p3: erfc(x) enclosed in [lo, hi] by MPFR's
 * erfc rounded down and up.
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * 2^-M·erfc(x) of erfc(x), and erfc(x) lies strictly between the points n and n + 1.
 * Outside, erfc(x) > 2 - 2^-25 for x ≤ -0x1.f64p1 (`Mathri.Erf.erf_big32`) and erfc(x) < 2^-150
 * for x ≥ 0x1.42p3 (`Mathri.Erfc.erfc_tiny32`), and erfc(x) lies in the cell below or above 1 for
 * 0 < |x| < 2^-26 (`Mathri.Erfc.erfc_near0`). The words, with their sign: WLO .. WPOS - 1 and
 * 0x80000000 + WLO .. 0x80000000 + WNEG - 1.
 *
 * Each input is first enclosed at 64 bits; only when that enclosure, widened by its margin, meets
 * the grid is it enclosed again at 160 bits, which decides. The 64-bit enclosure holds the 160-bit
 * one and its margin is not smaller, so the output is that of the 160-bit test alone.
 *
 *   cc -O2 -o tmd_erfcf_cell tools/tmd/tmd_erfcf_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_erfcf_cell 49 | diff - <(sed -n '/^-- BEGIN erfcfCellNear/,/^-- END erfcfCellNear/p' Mathri/Erfc/F32/CR/TMD.lean)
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
#define WPOS 0x41210000u /* 0x1.42p3 */
#define WNEG 0x407b2000u /* 0x1.f64p1 */
#define WLO 0x32800000u  /* 2^-26 */
#define NALL (WPOS + WNEG)
#define CHUNK (1u << 16)
#define NCH ((NALL + CHUNK - 1) / CHUNK)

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
    uint32_t c = ci * CHUNK, e = c + CHUNK < NALL ? c + CHUNK : NALL;
    for (uint32_t v = c; v < e; v++) {
      uint32_t u = v < WPOS ? v : 0x80000000u + (v - WPOS);
      if ((u & 0x7fffffffu) < WLO) continue;
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      uint32_t n;
      mpfr_erfc(lo, x, MPFR_RNDD);
      mpfr_erfc(hi, x, MPFR_RNDU);
      if (inside(lo, hi, b, t, &n)) continue;
      mpfr_erfc(lo1, x, MPFR_RNDD);
      mpfr_erfc(hi1, x, MPFR_RNDU);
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
  if (argc != 2) { fprintf(stderr, "usage: tmd_erfcf_cell M\n"); return 2; }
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
  printf("-- BEGIN erfcfCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END erfcfCellNear\n");
  fprintf(stderr, "done: %d listed, %lds\n", nfound, (long)(time(0) - t0));
  return 0;
}
