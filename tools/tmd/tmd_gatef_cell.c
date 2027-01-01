/*
 * The table-maker's-dilemma facts behind `mathri_siluf_cr` and `mathri_geluf_cr` (docs/siluf.md,
 * docs/geluf.md), decided with MPFR for every binary32 x with 2^-26 ≤ |x|, -END < x < BIG:
 *
 *   silu(x) = x/(1 + e^-x)              BIG = 18, END = 109
 *   gelu(x) = x·Φ(x) = x·erfc(-x/√2)/2  BIG = 6,  END = 14.375
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * 2^-M·|f(x)| of |f(x)|, and |f(x)| lies strictly between the points n and n + 1. Outside, theorems
 * give the cell (`Mathri.Special.Silu.gate_tiny`, `gate_big`, `gate_end`).
 *
 * f(x) and f(-x) come from one K(a) = f(-a)/-a, as f(a) = a·(1 - K(a)). Each K is first computed at
 * 80 bits, where every operation rounds to nearest and the relative error stays below 2^-74 (counted
 * at `eval`): when the value, widened by 2^-M + 2^-70, is strictly inside a cell, so is the exact one
 * with its margin. Otherwise the same at 240 bits, with 2^-M ± 2^-220, which must decide.
 *
 *   cc -O2 -o tmd_gatef_cell tools/tmd/tmd_gatef_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_gatef_cell silu 48 | diff - <(sed -n '/^-- BEGIN silufCellNear/,/^-- END silufCellNear/p' Mathri/Special/Silu/F32/CR/TMD.lean)
 *   ./tmd_gatef_cell gelu 48 | diff - <(sed -n '/^-- BEGIN gelufCellNear/,/^-- END gelufCellNear/p' Mathri/Special/Gelu/F32/CR/TMD.lean)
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
#define WLO 0x32800000u /* 2^-26 */
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y; } entry;
static int gelu;
static long marg;
static uint32_t wbig, wend, nch;

typedef struct { mpfr_t a, t, e, k, c, v, b, lo, hi, s; } scratch;

static void init(scratch *s, int p) {
  mpfr_init2(s->a, 24);
  mpfr_inits2(p, s->t, s->e, s->k, s->c, s->v, s->b, s->lo, s->hi, s->s, (mpfr_ptr)0);
  mpfr_sqrt_ui(s->s, 2, MPFR_RNDN);
}
static void clear(scratch *s) {
  mpfr_clears(s->a, s->t, s->e, s->k, s->c, s->v, s->b, s->lo, s->hi, s->s, (mpfr_ptr)0);
}

/* k = K(a) and c = 1 - K(a). With r = 2^-p:
 * silu: k = 1/(1 + e^a), c = e^a/(1 + e^a): errors r (exp), 2r, 3r, 5r relative.
 * gelu: t = a/√2 within 1.5 r + r/2 < 3r, erfc(t)/2 within 2t(t + 1)·3r < 700r (|t·erfc'/erfc| <
 * 2t(t + 1) and t < 10.2), and c = 1 - k ≥ 1/2, k ≤ 1/2: within 701r. In all below 2^-70 at p = 80. */
static void eval(scratch *s) {
  if (gelu) {
    mpfr_div(s->t, s->a, s->s, MPFR_RNDN);
    mpfr_erfc(s->k, s->t, MPFR_RNDN);
    mpfr_div_2ui(s->k, s->k, 1, MPFR_RNDN);
    mpfr_ui_sub(s->c, 1, s->k, MPFR_RNDN);
  } else {
    mpfr_exp(s->e, s->a, MPFR_RNDN);
    mpfr_add_ui(s->t, s->e, 1, MPFR_RNDN);
    mpfr_ui_div(s->k, 1, s->t, MPFR_RNDN);
    mpfr_div(s->c, s->e, s->t, MPFR_RNDN);
  }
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
  init(&f, 80);
  init(&q, 240);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= nch) break;
    uint64_t cnt = 0;
    uint32_t top = wbig > wend ? wbig : wend, u0 = WLO + ci * CHUNK;
    for (uint32_t u = u0; u < u0 + CHUNK && u < top; u++) {
      float xf; memcpy(&xf, &u, 4);
      mpfr_set_flt(f.a, xf, MPFR_RNDN); /* exact */
      eval(&f);
      for (int neg = 0; neg < 2; neg++) {
        if (u >= (neg ? wend : wbig)) continue;
        cnt++;
        uint32_t n, n1, n2;
        mpfr_mul(f.v, neg ? f.k : f.c, f.a, MPFR_RNDN);
        if (inside(&f, 70, 1, &n)) continue;
        mpfr_set_flt(q.a, xf, MPFR_RNDN);
        eval(&q);
        mpfr_mul(q.v, neg ? q.k : q.c, q.a, MPFR_RNDN);
        int i1 = inside(&q, 220, 1, &n1), i2 = inside(&q, 220, -1, &n2);
        if (i1 != i2) { fprintf(stderr, "margin not decided at 0x%08x\n", u); exit(1); }
        if (i1) continue;
        /* the cell of the exact value: v ± 2^-220 v */
        long m = marg;
        mpfr_mul_2si(q.b, q.v, -220, MPFR_RNDN);
        mpfr_sub(q.lo, q.v, q.b, MPFR_RNDD);
        mpfr_add(q.hi, q.v, q.b, MPFR_RNDU);
        (void)m;
        int on1, on2;
        n = idx25(q.lo, &on1);
        if (idx25(q.hi, &on2) != n || on1 || on2) {
          fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
        }
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u | (uint32_t)neg << 31; found[nfound].y = n; nfound++;
        pthread_mutex_unlock(&mu);
      }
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
  if (argc != 3 || (strcmp(argv[1], "silu") && strcmp(argv[1], "gelu"))) {
    fprintf(stderr, "usage: tmd_gatef_cell silu|gelu M\n");
    return 2;
  }
  gelu = argv[1][0] == 'g';
  marg = strtol(argv[2], 0, 10);
  wbig = gelu ? 0x40c00000u : 0x41900000u;
  wend = gelu ? 0x41660000u : 0x42da0000u;
  nch = (wend - WLO + CHUNK - 1) / CHUNK;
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
  printf("-- BEGIN %sfCellNear\n", argv[1]);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %sfCellNear\n", argv[1]);
  fprintf(stderr, "done: %llu inputs, %d listed, %lds\n", (unsigned long long)ninputs, nfound,
          (long)(time(0) - t0));
  return 0;
}
