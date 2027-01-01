/*
 * The table-maker's-dilemma facts behind `mathri_ndtrf_cr`, `mathri_expx2f_cr`, `mathri_expmx2f_cr`
 * and `mathri_npdff_cr` (docs/ndtrf.md, docs/expx2f.md, docs/npdff.md), decided with MPFR for every
 * binary32 x of the function's range:
 *
 *   ndtrf    Phi(x) = erfc(-x/sqrt 2)/2       2^-26 <= |x|, 0x1.c76074p3 > -x, x < 5.5625
 *   expx2f   e^(x^2)                          2^-13 <= x < 9.4375 with e^(x^2) < 2^128 - 2^103
 *   expmx2f  e^(-x^2)                         2^-13 <= x < 10.25
 *   npdff    e^(-x^2/2)/sqrt(2 pi)            2^-13 <= x < 14.5
 *
 * (the last three are even: x > 0 only). The exact value f(x) is enclosed in [lo, hi] by MPFR's
 * directed roundings. On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th
 * point is `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * 2^-M f(x) of f(x), and f(x) lies strictly between the points n and n + 1.
 *
 * Each input is first enclosed at 64 bits; only when that enclosure, widened by its margin, meets
 * the grid is it enclosed again at 160 bits, which decides.
 *
 *   cc -O2 -o tmd_ndtrf_cell tools/tmd/tmd_ndtrf_cell.c -lmpfr -lgmp -lpthread -lm
 *   ./tmd_ndtrf_cell ndtrf 48        (and expx2f, expmx2f, npdff: the number in the axiom's module)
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
static uint32_t WLO, WPOS, WNEG; /* |x| from WLO; x > 0 below WPOS, x < 0 above -WNEG */
static int fun;
#define NALL (WPOS + WNEG)
#define CHUNK (1u << 16)
#define NCH ((NALL + CHUNK - 1) / CHUNK)

typedef struct { uint32_t x, y; } entry;

static long marg = 0;

/* f(x) in [lo, hi]; w, k are scratch of the precision of lo, k = [k0, k1] encloses the constant:
 * 1/sqrt 2 for ndtrf, 1/sqrt(2 pi) for npdff. */
static void enclose(mpfr_t lo, mpfr_t hi, const mpfr_t x, mpfr_t w, const mpfr_t k0, const mpfr_t k1) {
  if (fun == 0) { /* erfc is decreasing: erfc(-x/sqrt 2) is increasing in x */
    int neg = mpfr_sgn(x) < 0;
    mpfr_mul(w, x, neg ? k1 : k0, MPFR_RNDD);
    mpfr_neg(w, w, MPFR_RNDN);
    mpfr_erfc(lo, w, MPFR_RNDD);
    mpfr_mul(w, x, neg ? k0 : k1, MPFR_RNDU);
    mpfr_neg(w, w, MPFR_RNDN);
    mpfr_erfc(hi, w, MPFR_RNDU);
    mpfr_div_2ui(lo, lo, 1, MPFR_RNDD);
    mpfr_div_2ui(hi, hi, 1, MPFR_RNDU);
    return;
  }
  mpfr_sqr(w, x, MPFR_RNDN); /* exact: 48 bits */
  if (fun == 3) mpfr_div_2ui(w, w, 1, MPFR_RNDN);
  if (fun != 1) mpfr_neg(w, w, MPFR_RNDN);
  int c = mpfr_exp(lo, w, MPFR_RNDD); /* x is not 0: e^w is no binary number */
  mpfr_set(hi, lo, MPFR_RNDN);
  if (c) mpfr_nextabove(hi);
  if (fun == 3) { mpfr_mul(lo, lo, k0, MPFR_RNDD); mpfr_mul(hi, hi, k1, MPFR_RNDU); }
}

static void constant(mpfr_t k, mpfr_rnd_t r) {
  mpfr_rnd_t q = r == MPFR_RNDD ? MPFR_RNDU : MPFR_RNDD;
  if (fun == 3) { mpfr_const_pi(k, q); mpfr_mul_2ui(k, k, 1, q); }
  else mpfr_set_ui(k, 2, q);
  mpfr_rec_sqrt(k, k, r);
}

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
  mpfr_t x, lo, hi, b, t, lo1, hi1, b1, w, k0, k1, w1, l0, l1;
  mpfr_init2(x, 24);
  mpfr_init2(t, 64);
  mpfr_inits2(64, lo, hi, b, (mpfr_ptr)0);
  mpfr_inits2(64, w, k0, k1, (mpfr_ptr)0);
  mpfr_inits2(160, lo1, hi1, b1, w1, l0, l1, (mpfr_ptr)0);
  constant(k0, MPFR_RNDD); constant(k1, MPFR_RNDU);
  constant(l0, MPFR_RNDD); constant(l1, MPFR_RNDU);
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
      enclose(lo, hi, x, w, k0, k1);
      if (inside(lo, hi, b, t, &n)) continue;
      enclose(lo1, hi1, x, w1, l0, l1);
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
  mpfr_clears(x, lo, hi, b, t, lo1, hi1, b1, w, k0, k1, w1, l0, l1, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  static const char *const names[] = {"ndtrf", "expx2f", "expmx2f", "npdff"};
  static const uint32_t wlo[] = {0x32800000u, 0x39000000u, 0x39000000u, 0x39000000u};
  static const uint32_t wpos[] = {0x40b20000u, 0, 0x41240000u, 0x41680000u};
  if (argc == 3) while (fun < 4 && strcmp(argv[1], names[fun])) fun++;
  if (argc != 3 || fun == 4) { fprintf(stderr, "usage: tmd_ndtrf_cell ndtrf|expx2f|expmx2f|npdff M\n"); return 2; }
  marg = strtol(argv[2], 0, 10);
  WLO = wlo[fun]; WPOS = wpos[fun]; WNEG = fun == 0 ? 0x4163b03au : 0;
  if (fun == 1) WPOS = 0x4116b560u; /* the last word below has e^(x^2) < (1 - 2^-25) 2^128 */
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
  printf("-- BEGIN %sCellNear\n", names[fun]);
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END %sCellNear\n", names[fun]);
  fprintf(stderr, "done: %d listed, %lds\n", nfound, (long)(time(0) - t0));
  return 0;
}
