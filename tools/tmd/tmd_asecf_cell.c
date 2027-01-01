/*
 * The table-maker's-dilemma facts behind `mathri_asecf_cr` and `mathri_asecf_in` (docs/asec.md), decided
 * with MPFR for every binary32 x with 1 < |x| < 2^26, both signs (asec(-x) = pi - asec(x) has cells of
 * its own): asec(x) = acos(1/x).
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * 2^-M*F(x) of F(x), and F(x) lies strictly between the points n and n + 1.
 *
 * Each input is first evaluated once at 96 bits (precision P1): 1/x and acos rounded to nearest. For
 * |x| >= 1 + 2^-23, 1 - 1/|x| > 2^-24, so the error of 1/x moves acos by less than 2^-70, relative; the
 * test is made on an interval of 2^-60, relative, around the value, widened by the margin. Only when
 * that meets the grid is x enclosed at 200 bits, with 2^-160, which decides. The first interval holds
 * the second and its margin is not smaller, so the output is that of the second test alone.
 *
 *   cc -O2 -o tmd_asecf_cell tools/tmd/tmd_asecf_cell.c -lmpfr -lgmp -lm -lpthread
 *   ./tmd_asecf_cell 50 | diff - <(sed -n '/^-- BEGIN asecfCellNear/,/^-- END asecfCellNear/p' Mathri/Special/Asec/F32/CR/TMD.lean)
 *
 * NTHREADS sets the threads (default 4). A second and third argument restrict the words of |x| (hex),
 * for timing only. Progress goes to stderr every 30 s.
 */
#include <mpfr.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXE 65536
#define CHUNK (1u << 14)

typedef struct { uint32_t x, y; } entry;
static uint32_t wlo = 0x3f800001u, whi = 0x4c800000u;
static long marg;
static uint32_t next_chunk, done;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound;

/* The index of the greatest point of the 25-bit grid at or below v > 0; *on when v is that point. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  float w1 = nextafterf(w, INFINITY);
  mpfr_set_d(t, ((double)w + (double)w1) / 2, MPFR_RNDN); /* exact in binary64 */
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

/* F(x) at the precision of f, and whether F(x)(1 -+ (2^-M + 2^-e)) lie strictly in one cell *n. */
static int inside(float x, long e, mpfr_t f, mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t, uint32_t *n) {
  int on1, on2;
  mpfr_set_flt(f, x, MPFR_RNDN);
  mpfr_ui_div(f, 1, f, MPFR_RNDN);
  mpfr_acos(f, f, MPFR_RNDN);
  mpfr_mul_2si(b, f, -marg, MPFR_RNDU);
  mpfr_mul_2si(t, f, -e, MPFR_RNDU);
  mpfr_add(b, b, t, MPFR_RNDU);
  mpfr_sub(lo, f, b, MPFR_RNDD);
  mpfr_add(hi, f, b, MPFR_RNDU);
  *n = idx25(lo, t, &on1);
  return idx25(hi, t, &on2) == *n && !on1 && !on2;
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t f, lo, hi, b, t, f1, lo1, hi1, b1, t1;
  mpfr_inits2(96, f, lo, hi, b, t, (mpfr_ptr)0);
  mpfr_inits2(200, f1, lo1, hi1, b1, t1, (mpfr_ptr)0);
  uint32_t nch = (whi - wlo + CHUNK - 1) / CHUNK;
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= nch) break;
    uint32_t c = wlo + ci * CHUNK, e = c + CHUNK < whi ? c + CHUNK : whi;
    for (uint32_t u = c; u < e; u++)
      for (int s = 0; s < 2; s++) {
        uint32_t w = u | (uint32_t)s << 31, n;
        float x;
        memcpy(&x, &w, 4);
        if (inside(x, 60, f, lo, hi, b, t, &n)) continue;
        if (inside(x, 160, f1, lo1, hi1, b1, t1, &n)) continue;
        /* the cell itself: F(x)(1 -+ 2^-160) */
        int on1, on2;
        mpfr_mul_2si(b1, f1, -160, MPFR_RNDU);
        mpfr_sub(lo1, f1, b1, MPFR_RNDD);
        mpfr_add(hi1, f1, b1, MPFR_RNDU);
        n = idx25(lo1, t1, &on1);
        if (idx25(hi1, t1, &on2) != n || on1 || on2) {
          fprintf(stderr, "cell not decided at 0x%08x\n", w); exit(1);
        }
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = w; found[nfound].y = n; nfound++;
        pthread_mutex_unlock(&mu);
      }
    pthread_mutex_lock(&mu);
    done++;
    pthread_mutex_unlock(&mu);
  }
  mpfr_clears(f, lo, hi, b, t, f1, lo1, hi1, b1, t1, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc != 2 && argc != 4) { fprintf(stderr, "usage: tmd_asecf_cell M [LO HI]\n"); return 2; }
  marg = strtol(argv[1], 0, 10);
  if (argc == 4) { wlo = strtoul(argv[2], 0, 16); whi = strtoul(argv[3], 0, 16); }
  int nt = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : 4;
  if (nt < 1 || nt > 256) nt = 4;
  uint32_t nch = (whi - wlo + CHUNK - 1) / CHUNK;
  pthread_t th[256];
  time_t t0 = time(0), last = t0;
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t d = done; int nf = nfound;
    pthread_mutex_unlock(&mu);
    if (d >= nch) break;
    struct timespec ts = {0, 100000000};
    nanosleep(&ts, 0);
    if (time(0) - last >= 30) {
      last = time(0);
      fprintf(stderr, "%u/%u chunks, %d listed, %lds\n", d, nch, nf, (long)(last - t0));
    }
  }
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN asecfCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END asecfCellNear\n");
  fprintf(stderr, "done: %d listed, %lds\n", nfound, (long)(time(0) - t0));
  return 0;
}
