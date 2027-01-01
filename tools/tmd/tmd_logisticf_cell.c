/*
 * The table-maker's-dilemma facts behind `mathri_logisticf_cr`, `mathri_log1pexpf_cr` and
 * `mathri_logitf_cr` (docs/logistic.md), decided with MPFR:
 *
 *   logistic: 1/(1 + e^-x)       for every binary32 x with 2^-15 <= |x|, -104 < x < 18;
 *   log1pexp: log(1 + e^x)       for every binary32 x with -104 < x < 24;
 *   logit:    |log(x/(1 - x))|   for every binary32 x with 0 < x < 1, x != 1/2.
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within 2^-M·f(x)
 * of f(x), and f(x) lies strictly between the points n and n + 1.
 *
 * f(x) is computed with 88 bits, rounded to nearest, by operations that lose no accuracy
 * (y = e^-x, 1/(1 + y); log1p(e^x); log1p(|2x - 1|/min(x, 1 - x))): each of the at most five
 * roundings is within 2^-88, relatively, and passes to the result with a factor of at most 1, so
 * that f(x) lies in [y - 2^-84·y, y + 2^-84·y]. Only when that enclosure, widened by the margin, meets the
 * grid is it made again with 200 bits (within 2^-196·y), which decides.
 *
 * Two cheaper first enclosures, by MPFR's additions and products alone, take most inputs of the
 * last two functions:
 * - log1pexp, |x| < 2^-10: log 2 + x/2 + x^2/8 - x^4/192, whose remainder is below x^6/1000
 *   (the next term of the series is x^6/2880), hence below 2^-69 of the value;
 * - logit, x = m·2^-e with 1 <= m < 2 and 21 <= e <= 126: e·log 2 - log m - (x + x^2/2 + x^3/3),
 *   whose remainder is below x^4 <= 2^-80, hence below 2^-82 of the value (above 13), with one
 *   logarithm for the 106 inputs of a significand m.
 * An input that they do not clear goes through the computation above.
 * log1pexp increases: for |x| < 2^-30 its values at -2^-30 and 2^-30, widened, lie in one cell
 * (checked), and with them all between.
 *
 *   cc -O2 -o tmd_logisticf_cell tools/tmd/tmd_logisticf_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_logisticf_cell logistic 50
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
#define CHUNK (1u << 16)

typedef struct { uint32_t x, y; } entry;
typedef struct { uint32_t lo, hi; } range; /* the words lo .. hi - 1 */

static long marg;
static int fn; /* 0 logistic, 1 log1pexp, 2 logit */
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
  if (fn == 0) {
    mpfr_neg(w->a, x, MPFR_RNDN);
    mpfr_exp(w->y, w->a, MPFR_RNDN);
    mpfr_add_ui(w->y, w->y, 1, MPFR_RNDN);
    mpfr_ui_div(w->y, 1, w->y, MPFR_RNDN);
  } else if (fn == 1) {
    mpfr_exp(w->y, x, MPFR_RNDN);
    mpfr_log1p(w->y, w->y, MPFR_RNDN);
  } else {
    mpfr_mul_2ui(w->y, x, 1, MPFR_RNDN); /* exact */
    mpfr_ui_sub(w->y, 1, w->y, MPFR_RNDN);
    if (mpfr_sgn(w->y) > 0) mpfr_div(w->y, w->y, x, MPFR_RNDN);
    else {
      mpfr_ui_sub(w->a, 1, x, MPFR_RNDN);
      mpfr_div(w->y, w->y, w->a, MPFR_RNDN);
      mpfr_neg(w->y, w->y, MPFR_RNDN);
    }
    mpfr_log1p(w->y, w->y, MPFR_RNDN);
  }
}

/* log1p(e^x) for |x| < 2^-10; l2 = log 2. */
static void f_small(work *w, mpfr_t x, mpfr_t l2) {
  mpfr_sqr(w->a, x, MPFR_RNDN);            /* x^2 */
  mpfr_div_2ui(w->lo, w->a, 3, MPFR_RNDN);
  mpfr_div_2ui(w->y, x, 1, MPFR_RNDN);
  mpfr_add(w->y, w->y, w->lo, MPFR_RNDN);
  mpfr_sqr(w->a, w->a, MPFR_RNDN);
  mpfr_div_ui(w->a, w->a, 192, MPFR_RNDN);
  mpfr_sub(w->y, w->y, w->a, MPFR_RNDN);
  mpfr_add(w->y, w->y, l2, MPFR_RNDN);
}

/* -log(x/(1 - x)) for x = m·2^-e, 21 <= e <= 126, lm = log m. */
static void f_logit(work *w, mpfr_t x, mpfr_t el2, mpfr_t lm) {
  mpfr_div_ui(w->a, x, 3, MPFR_RNDN);      /* x + x^2/2 + x^3/3 = x(1 + x(1/2 + x/3)) */
  mpfr_add_d(w->a, w->a, 0.5, MPFR_RNDN);
  mpfr_mul(w->a, w->a, x, MPFR_RNDN);
  mpfr_add_ui(w->a, w->a, 1, MPFR_RNDN);
  mpfr_mul(w->a, w->a, x, MPFR_RNDN);
  mpfr_sub(w->y, el2, lm, MPFR_RNDN);
  mpfr_sub(w->y, w->y, w->a, MPFR_RNDN);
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
  ws.err = fn == 1 ? 69 : 81;
  mpfr_init2(l2, 200);
  mpfr_const_log2(l2, MPFR_RNDN);
  mpfr_init2(lm, 88);
  for (int e = 0; e < 127; e++) { mpfr_init2(el2[e], 100); mpfr_mul_ui(el2[e], l2, e, MPFR_RNDN); }
  for (;;) {
    pthread_mutex_lock(&mu);
    uint64_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= nch) break;
    if (fn == 2 && ci < 256) { /* the significands m = 1 + v/2^23 with every e, 21 <= e <= 126 */
      for (uint32_t v = (uint32_t)ci << 15; v < ((uint32_t)ci + 1) << 15; v++) {
        mpfr_set_ui_2exp(x, (1u << 23) + v, -23, MPFR_RNDN); /* exact */
        mpfr_log(lm, x, MPFR_RNDN);
        for (int e = 21; e <= 126; e++) {
          uint32_t u = (uint32_t)(127 - e) << 23 | v, n;
          mpfr_set_ui_2exp(x, (1u << 23) + v, -23 - e, MPFR_RNDN);
          f_logit(&ws, x, el2[e], lm);
          if (!inside(&ws, t, 1, &n)) full(u, x, t, &w, &w1);
        }
      }
      pthread_mutex_lock(&mu);
      done++;
      pthread_mutex_unlock(&mu);
      continue;
    }
    if (fn == 2) ci -= 256;
    uint64_t c = ci * CHUNK, e = c + CHUNK < nw ? c + CHUNK : nw;
    for (uint64_t v = c; v < e; v++) {
      uint32_t u = (uint32_t)(v < n0 ? rs[0].lo + v : rs[1].lo + (v - n0));
      if (fn == 2 && u == 0x3f000000u) continue;
      float xf;
      memcpy(&xf, &u, 4);
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      uint32_t n;
      if (fn == 1 && fabsf(xf) < 0x1p-10f) {
        f_small(&ws, x, l2);
        if (inside(&ws, t, 1, &n)) continue;
      }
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
  static const char *const names[3] = {"logistic", "log1pexp", "logit"};
  for (fn = 0; argc == 3 && fn < 3 && strcmp(argv[1], names[fn]); fn++) {}
  if (argc != 3 || fn == 3) { fprintf(stderr, "usage: tmd_logisticf_cell logistic|log1pexp|logit M\n"); return 2; }
  marg = strtol(argv[2], 0, 10);
  if (fn == 0) {
    rs[0] = (range){0x38000000u, 0x41900000u}; /* 2^-15 .. 18 */
    rs[1] = (range){0xb8000000u, 0xc2d00000u}; /* -2^-15 .. -104 */
  } else if (fn == 1) {
    rs[0] = (range){0x30800000u, 0x41c00000u}; /* 2^-30 .. 24 */
    rs[1] = (range){0xb0800000u, 0xc2d00000u}; /* -2^-30 .. -104 */
    mpfr_t x, t;
    work w;
    uint32_t a, b;
    mpfr_init2(x, 24); mpfr_init2(t, 53); winit(&w, 200);
    mpfr_set_d(x, -0x1p-30, MPFR_RNDN); f(&w, x);
    int ok = inside(&w, t, 1, &a);
    mpfr_set_d(x, 0x1p-30, MPFR_RNDN); f(&w, x);
    ok = ok && inside(&w, t, 1, &b) && a == b;
    if (!ok) { fprintf(stderr, "|x| < 2^-30 is not in one cell\n"); return 1; }
  } else {
    rs[0] = (range){1u, 0x00800000u};          /* the subnormals */
    rs[1] = (range){0x35800000u, 0x3f800000u}; /* 2^-20 .. 1; the others by significand */
  }
  n0 = rs[0].hi - rs[0].lo;
  nall = nw = n0 + (rs[1].hi - rs[1].lo);
  nch = (nall + CHUNK - 1) / CHUNK + (fn == 2 ? 256 : 0);
  if (fn == 2) nall += (uint64_t)106 << 23;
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
  printf("-- BEGIN %sfCellNear\n", names[fn]);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %sfCellNear\n", names[fn]);
  fprintf(stderr, "done: %d listed, %lds, %llu inputs\n", nfound, (long)(time(0) - t0), (unsigned long long)nall);
  return 0;
}
