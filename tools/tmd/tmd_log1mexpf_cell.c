/*
 * The table-maker's-dilemma fact behind `mathri_log1mexpf_cr` (docs/exprel.md), decided with MPFR:
 *
 *   f(x) = -log(1 - e^x)         for every binary32 x with -104 < x < 0.
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within 2^-M·f(x)
 * of f(x), and f(x) lies strictly between the points n and n + 1.
 *
 * f(x) is computed with 88 bits, rounded to nearest, as -log1p(-e^x) for x < -11/16 and as
 * -log(-expm1(x)) from there on: the two roundings are within 2^-88, relatively, the first passes to
 * the result with a factor below 3/2, so that f(x) lies in [y - 2^-84·y, y + 2^-84·y]. Only when
 * that enclosure, widened by the margin, meets the grid is it made again with 200 bits (within
 * 2^-196·y), which decides.
 *
 * A cheaper first enclosure, by MPFR's additions and products alone, takes most inputs near 0: for
 * -x = t = m·2^-e with 1 <= m < 2 and 21 <= e <= 126, f(x) = e·log 2 - log m + t/2 - t^2/24 + r,
 * 0 <= r <= t^4/2880 <= 2^-91 (log(sinh(u)/u) = u^2/6 - u^4/180 + ..., u = t/2), below 2^-94 of the
 * value (above 13), with one logarithm for the 106 inputs of a significand m. An input that it does
 * not clear goes through the computation above.
 *
 *   cc -O2 -o tmd_log1mexpf_cell tools/tmd/tmd_log1mexpf_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_log1mexpf_cell 49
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
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y; } entry;
typedef struct { uint32_t lo, hi; } range; /* the words lo .. hi - 1 */

static long marg;
static range rs[2];
static uint64_t n0, nw, nall; /* words of rs[0], of both, inputs in all */

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  uint32_t u1 = u + 1;
  float w1;
  memcpy(&w1, &u1, 4);
  mpfr_set_d(t, ((double)w + (double)w1) / 2, MPFR_RNDN); /* exact, subnormals included */
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

typedef struct { mpfr_t y, a, lo, hi, b; long err; } work;
static void winit(work *w, int prec) {
  mpfr_inits2(prec, w->y, w->a, w->lo, w->hi, w->b, (mpfr_ptr)0);
  w->err = prec - 4;
}

static void f(work *w, mpfr_t x) {
  if (mpfr_cmp_d(x, -0.6875) < 0) {
    mpfr_exp(w->a, x, MPFR_RNDN);
    mpfr_neg(w->a, w->a, MPFR_RNDN);
    mpfr_log1p(w->y, w->a, MPFR_RNDN);
  } else {
    mpfr_expm1(w->a, x, MPFR_RNDN);
    mpfr_neg(w->a, w->a, MPFR_RNDN);
    mpfr_log(w->y, w->a, MPFR_RNDN);
  }
  mpfr_neg(w->y, w->y, MPFR_RNDN);
}

/* f(-t) for t = m·2^-e, 21 <= e <= 126, lm = log m. */
static void f_small(work *w, mpfr_t t, mpfr_t el2, mpfr_t lm) {
  mpfr_div_ui(w->a, t, 12, MPFR_RNDN);     /* t/2 - t^2/24 = (1 - t/12)·t/2 */
  mpfr_ui_sub(w->a, 1, w->a, MPFR_RNDN);
  mpfr_mul(w->a, w->a, t, MPFR_RNDN);
  mpfr_div_2ui(w->a, w->a, 1, MPFR_RNDN);
  mpfr_sub(w->y, el2, lm, MPFR_RNDN);
  mpfr_add(w->y, w->y, w->a, MPFR_RNDN);
}

/* Whether y, widened by its error and (margin) by 2^-M·y, lies strictly inside one cell n. */
static int inside(work *w, mpfr_t t, int margin, uint32_t *n) {
  int on1, on2;
  mpfr_mul_2si(w->b, w->y, -w->err, MPFR_RNDU);
  if (margin) { /* 2^-M·f(x) <= 2^-M·(y + b) */
    mpfr_add(w->hi, w->y, w->b, MPFR_RNDU);
    mpfr_mul_2si(w->hi, w->hi, -marg, MPFR_RNDU);
    mpfr_add(w->b, w->b, w->hi, MPFR_RNDU);
  }
  mpfr_sub(w->lo, w->y, w->b, MPFR_RNDD);
  mpfr_add(w->hi, w->y, w->b, MPFR_RNDU);
  *n = idx25(w->lo, t, &on1);
  return idx25(w->hi, t, &on2) == *n && !on1 && !on2;
}

static uint64_t next_chunk = 0, done = 0, nch;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

/* The input u by the full computation, listed if it is near the grid. */
static void full(uint32_t u, mpfr_t x, mpfr_t t, work *w, work *w1) {
  uint32_t n, n2;
  f(w, x);
  if (inside(w, t, 1, &n)) return;
  f(w1, x);
  if (!inside(w1, t, 0, &n)) { fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1); }
  if (!inside(w1, t, 1, &n2)) {
    pthread_mutex_lock(&mu);
    if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
    found[nfound].x = u; found[nfound].y = n; nfound++;
    pthread_mutex_unlock(&mu);
  }
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, t;
  work w, w1;
  mpfr_init2(x, 24);
  mpfr_init2(t, 53);
  winit(&w, 88);
  winit(&w1, 200);
  mpfr_t l2, lm, el2[127];
  work ws;
  winit(&ws, 88);
  ws.err = 81;
  mpfr_init2(l2, 200);
  mpfr_const_log2(l2, MPFR_RNDN);
  mpfr_init2(lm, 88);
  for (int e = 0; e < 127; e++) { mpfr_init2(el2[e], 100); mpfr_mul_ui(el2[e], l2, e, MPFR_RNDN); }
  for (;;) {
    pthread_mutex_lock(&mu);
    uint64_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= nch) break;
    if (ci < 256) { /* the significands m = 1 + v/2^23 with every e, 21 <= e <= 126 */
      for (uint32_t v = (uint32_t)ci << 15; v < ((uint32_t)ci + 1) << 15; v++) {
        mpfr_set_ui_2exp(x, (1u << 23) + v, -23, MPFR_RNDN); /* exact */
        mpfr_log(lm, x, MPFR_RNDN);
        for (int e = 21; e <= 126; e++) {
          uint32_t u = 0x80000000u | (uint32_t)(127 - e) << 23 | v, n;
          mpfr_set_ui_2exp(x, (1u << 23) + v, -23 - e, MPFR_RNDN);
          f_small(&ws, x, el2[e], lm);
          if (inside(&ws, t, 1, &n)) continue;
          mpfr_neg(x, x, MPFR_RNDN);
          full(u, x, t, &w, &w1);
        }
      }
      pthread_mutex_lock(&mu);
      done++;
      pthread_mutex_unlock(&mu);
      continue;
    }
    ci -= 256;
    uint64_t c = ci * CHUNK, e = c + CHUNK < nw ? c + CHUNK : nw;
    for (uint64_t v = c; v < e; v++) {
      uint32_t u = (uint32_t)(v < n0 ? rs[0].lo + v : rs[1].lo + (v - n0));
      float xf;
      memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      full(u, x, t, &w, &w1);
    }
    pthread_mutex_lock(&mu);
    done++;
    pthread_mutex_unlock(&mu);
  }
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: tmd_log1mexpf_cell M\n"); return 2; }
  marg = strtol(argv[1], 0, 10);
  rs[0] = (range){0x80000001u, 0x80800000u}; /* the subnormals */
  rs[1] = (range){0xb5800000u, 0xc2d00000u}; /* -2^-20 .. -104; the others by significand */
  n0 = rs[0].hi - rs[0].lo;
  nall = nw = n0 + (rs[1].hi - rs[1].lo);
  nch = (nall + CHUNK - 1) / CHUNK + 256;
  nall += (uint64_t)106 << 23;
  int nt = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : 4;
  if (nt < 1 || nt > 256) nt = 4;
  pthread_t th[256];
  time_t t0 = time(0);
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint64_t d = done; int nf = nfound;
    pthread_mutex_unlock(&mu);
    if (d >= nch) break;
    struct timespec ts = {1, 0};
    nanosleep(&ts, 0);
    time_t now = time(0);
    if ((now - t0) % 30 == 0)
      fprintf(stderr, "%llu/%llu chunks, %d listed, %lds\n", (unsigned long long)d,
              (unsigned long long)nch, nf, (long)(now - t0));
  }
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN log1mexpfCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END log1mexpfCellNear\n");
  fprintf(stderr, "done: %d listed, %lds, %llu inputs\n", nfound, (long)(time(0) - t0), (unsigned long long)nall);
  return 0;
}
