/*
 * The table-maker's-dilemma fact behind `mathri_erfif_cr` (docs/erfif.md), decided with MPFR for every
 * binary32 x with 0 < x < WTOP, from where erfi(x) > 2^128:
 *
 *   erfi(x) = 2/sqrt(pi)·∫_0^x e^(t^2) dt = 2/sqrt(pi)·Σ x^(2n+1)/(n!·(2n + 1))
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * 2^-M·erfi(x) of erfi(x), and erfi(x) lies strictly between the points n and n + 1.
 *
 * erfi(x) is first computed at 96 bits, where every operation rounds to nearest: the terms are
 * positive, each within 4n·2^-96 and at most 400 of them, and the rest of the series is below
 * 2^-90 of it, so the relative error stays below 2^-76. When the value, widened by 2^-M + 2^-70, is
 * strictly inside a cell, so is the exact one with its margin. Otherwise the same at 256 bits, with
 * 2^-M ± 2^-220, which must decide.
 *
 *   cc -O2 -o tmd_erfif_cell tools/tmd/tmd_erfif_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_erfif_cell 49 | diff - <(sed -n '/^-- BEGIN erfifCellNear/,/^-- END erfifCellNear/p' Mathri/Special/Erfi/F32/CR/TMD.lean)
 *
 * NTHREADS sets the threads (default 4). Progress goes to stderr every 30 s.
 */
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXE 65536
#define WTOP 0x411916d8u /* 9.568077 */
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y; } entry;
static long marg;
static uint32_t nch;

typedef struct { mpfr_t a, t, e, k, c, v, b, lo, hi, s; } scratch;

static void init(scratch *s, int p) {
  mpfr_init2(s->a, 24);
  mpfr_inits2(p, s->t, s->e, s->k, s->c, s->v, s->b, s->lo, s->hi, s->s, (mpfr_ptr)0);
  mpfr_const_pi(s->s, MPFR_RNDN);
  mpfr_sqrt(s->s, s->s, MPFR_RNDN);
  mpfr_ui_div(s->s, 2, s->s, MPFR_RNDN); /* 2/sqrt(pi) */
}
static void clear(scratch *s) {
  mpfr_clears(s->a, s->t, s->e, s->k, s->c, s->v, s->b, s->lo, s->hi, s->s, (mpfr_ptr)0);
}

/* v = erfi(a) by its series, the rest below 2^-tail of it: from n > 2z on the terms fall by half. */
static void eval(scratch *s, int tail) {
  mpfr_sqr(s->e, s->a, MPFR_RNDN); /* z = a^2, exact */
  mpfr_set(s->t, s->a, MPFR_RNDN); /* a·z^n/n! */
  mpfr_set(s->v, s->a, MPFR_RNDN);
  double z = mpfr_get_d(s->e, MPFR_RNDU);
  for (unsigned long n = 1;; n++) {
    mpfr_mul(s->t, s->t, s->e, MPFR_RNDN);
    mpfr_div_ui(s->t, s->t, n, MPFR_RNDN);
    mpfr_div_ui(s->k, s->t, 2 * n + 1, MPFR_RNDN);
    if (mpfr_zero_p(s->k)) break;
    mpfr_add(s->v, s->v, s->k, MPFR_RNDN);
    if ((double)n > 2 * z && mpfr_get_exp(s->k) < mpfr_get_exp(s->v) - tail - 2) break;
  }
  mpfr_mul(s->v, s->v, s->s, MPFR_RNDN);
}

/* The index n of the greatest point of the 25-bit grid at or below v > 0, *on set when v is it. */
static uint32_t idx25(const mpfr_t v, int *on) {
  long ex = mpfr_get_exp(v); /* v = m·2^ex, 1/2 ≤ m < 1 */
  mpfr_t w;
  mpfr_init2(w, 25);
  uint32_t n;
  if (ex <= -126) { /* below 2^-126: multiples of 2^-150 */
    mpfr_t q;
    mpfr_init2(q, mpfr_get_prec(v));
    mpfr_mul_2si(q, v, 150, MPFR_RNDN);
    n = (uint32_t)mpfr_get_ui(q, MPFR_RNDD);
    *on = mpfr_cmp_ui(q, n) == 0;
    mpfr_clear(q);
  } else { /* 25 bits: N·2^(ex - 25), 2^24 ≤ N < 2^25, = (2^24 + n mod 2^24)·2^(n/2^24 - 151) */
    mpfr_set(w, v, MPFR_RNDD);
    *on = mpfr_cmp(w, v) == 0;
    mpfr_mul_2si(w, w, 25 - ex, MPFR_RNDN);
    n = (uint32_t)mpfr_get_ui(w, MPFR_RNDD) - (1u << 24) + ((uint32_t)(ex + 126) << 24);
  }
  mpfr_clear(w);
  return n;
}

/* Whether [v - b, v + b], b = 2^-M·v + 2^-g·v (or - for sg < 0), lies strictly inside a cell. */
static int inside(scratch *s, long g, int sg, uint32_t *n) {
  int on1, on2;
  mpfr_mul_2si(s->b, s->v, -marg, MPFR_RNDN);
  mpfr_mul_2si(s->t, s->v, -g, MPFR_RNDN);
  if (sg > 0) mpfr_add(s->b, s->b, s->t, MPFR_RNDN); else mpfr_sub(s->b, s->b, s->t, MPFR_RNDN);
  mpfr_sub(s->lo, s->v, s->b, MPFR_RNDD);
  mpfr_add(s->hi, s->v, s->b, MPFR_RNDU);
  *n = idx25(s->lo, &on1);
  return idx25(s->hi, &on2) == *n && !on1 && !on2;
}

static uint32_t next_chunk = 0, done = 0;
static uint64_t ninputs = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void *run(void *arg) {
  (void)arg;
  scratch f, q;
  init(&f, 96);
  init(&q, 256);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= nch) break;
    uint64_t cnt = 0;
    uint32_t u0 = ci * CHUNK;
    for (uint32_t u = u0 ? u0 : 1; u < u0 + CHUNK && u < WTOP; u++) {
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(f.a, xf, MPFR_RNDN); /* exact */
      eval(&f, 90);
      cnt++;
      uint32_t n, n1, n2;
      if (inside(&f, 70, 1, &n)) continue;
      mpfr_set_flt(q.a, xf, MPFR_RNDN);
      eval(&q, 240);
      int i1 = inside(&q, 220, 1, &n1), i2 = inside(&q, 220, -1, &n2);
      if (i1 != i2) { fprintf(stderr, "margin not decided at 0x%08x\n", u); exit(1); }
      if (i1) continue;
      /* the cell of the exact value: v ± 2^-220 v */
      mpfr_mul_2si(q.b, q.v, -220, MPFR_RNDN);
      mpfr_sub(q.lo, q.v, q.b, MPFR_RNDD);
      mpfr_add(q.hi, q.v, q.b, MPFR_RNDU);
      int on1, on2;
      n = idx25(q.lo, &on1);
      if (idx25(q.hi, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
      }
      pthread_mutex_lock(&mu);
      if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
      found[nfound].x = u; found[nfound].y = n; nfound++;
      pthread_mutex_unlock(&mu);
    }
    pthread_mutex_lock(&mu);
    done++;
    ninputs += cnt;
    pthread_mutex_unlock(&mu);
  }
  clear(&f);
  clear(&q);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: tmd_erfif_cell M\n"); return 2; }
  marg = strtol(argv[1], 0, 10);
  nch = (WTOP + CHUNK - 1) / CHUNK;
  int nt = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : 4;
  if (nt < 1 || nt > 256) nt = 4;
  pthread_t th[256];
  time_t t0 = time(0);
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t d = done; int nf = nfound;
    pthread_mutex_unlock(&mu);
    if (d >= nch) break;
    struct timespec ts = {1, 0};
    nanosleep(&ts, 0);
    time_t now = time(0);
    if ((now - t0) % 30 == 0)
      fprintf(stderr, "%u/%u chunks, %d listed, %lds\n", d, (unsigned)nch, nf, (long)(now - t0));
  }
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN erfifCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END erfifCellNear\n");
  fprintf(stderr, "done: %llu inputs, %d listed, %lds\n", (unsigned long long)ninputs, nfound,
          (long)(time(0) - t0));
  return 0;
}
