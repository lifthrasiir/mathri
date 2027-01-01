/*
 * The table-maker's-dilemma fact behind `mathri_lgammaf_cr` (docs/lgamma.md), decided with MPFR for
 * every binary32 x of its domain: x finite, 0 < x < 0x1.895f1cp121 (the least x with
 * RN(lgamma x) = +inf) or x < 0 not an integer, and x none of 1, 2 (where lgamma x = 0).
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n and the sign s of lgamma x exactly when the interval
 * [|l| - b, |l| + b], l = lgamma x = log|Γ(x)|, b = (A·|l| + B)·2^-52, does not lie strictly
 * between the points n and n + 1 (or reaches 0), where |l| lies strictly between them. With
 * `reg`, (A, B) is that of `Mathri.TMD.lgB`, the accuracy of the program's path at x:
 *
 *   x >= 0x1.18522p5           (16, 0)    Stirling's series
 *   x < -42.5                  (32, 0)    the reflection
 *   |x| < 2^-18                (9, 21)    log of tgammaf's kernel, its paths 2^-50,
 *   -2.5 <= x < 6.5            (9, 33)      2^-48
 *   elsewhere                  (9, 81)      and 2^-46
 *
 * and with R K (both at most 52), (2^(52-R), 2^(52-K)): b = 2^-R·|l| + 2^-K.
 *
 * Each input is first approximated by A(x) at 128 bits with MPFR's elementary functions (not
 * mpfr_lgamma, which is slow): for y >= 32 Stirling's series to the term in B_20 (the rest below
 * 2^-100), below 32 the shift lgamma(y) = lgamma(y + n) - log(y (y + 1) … (y + n - 1)), and for
 * x < 0 the reflection lgamma(x) = log π - log|sin(π r)| - lgamma(1 - x), r = x - round(x) (exact).
 * Its error is below 2^-90 + 2^-110·|l| (terms of magnitude below 2^28 for x < 0, 30 or so
 * operations at 128 bits). Only when A(x), widened by b(x) and 2^-80 (1 + |A(x)|), meets the grid
 * is x decided with mpfr_lgamma: l enclosed at 64 bits, then at 160 bits, as in
 * tools/tmd/tmd_tgammaf_cell.c. The listing is that of the 160-bit test.
 *
 *   cc -O2 -o tmd_lgammaf_cell tools/tmd/tmd_lgammaf_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_lgammaf_cell reg [DUMP]
 *   ./tmd_lgammaf_cell R K [DUMP]
 *   ./tmd_lgammaf_cell check N      (A against mpfr_lgamma on N random words and near the zeros)
 *
 * With DUMP, every listed input also goes to the file DUMP as "word |l| d" (d the distance of |l|
 * to the nearest grid point, both as doubles), from which the listing of any R' >= R, K' >= K
 * follows. NTHREADS sets the threads (default 10). Progress goes to stderr every 30 s.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXE (1 << 22)
#define CHUNK (1u << 18)
#define NCH ((1u << 31) / CHUNK) /* per sign */
#define P 128

typedef struct { uint32_t x, n; int s; double l, d; } entry;

static long R, K;
static int REG;

/* (A, B) of b = (A·|l| + B)·2^-52 at x. */
static void ab(float x, long *a, long *b) {
  if (!REG) { *a = 1L << (52 - R); *b = 1L << (52 - K); return; }
  if (x >= 0x1.18522p5f) { *a = 16; *b = 0; }
  else if (x < -42.5f) { *a = 32; *b = 0; }
  else if (fabsf(x) < 0x1p-18f) { *a = 9; *b = 21; }
  else if (-2.5f <= x && x < 6.5f) { *a = 9; *b = 33; }
  else { *a = 9; *b = 81; }
}
static uint32_t OVFW; /* the word of 0x1.895f1cp121 */

/* B_2k / (2k (2k - 1)), k = 1 … 10, as numerator / denominator. */
static const long BN[10] = {1, -1, 1, -1, 1, -691, 1, -3617, 43867, -174611};
static const long BD[10] = {12, 360, 1260, 1680, 1188, 360360, 156, 122400, 244188, 125400};

typedef struct { mpfr_t a, b, c, y, t, lp, l2p; } ws;

static void ws_init(ws *w) {
  mpfr_inits2(P, w->a, w->b, w->c, w->y, w->t, w->lp, w->l2p, (mpfr_ptr)0);
  mpfr_const_pi(w->lp, MPFR_RNDN);
  mpfr_mul_2ui(w->l2p, w->lp, 1, MPFR_RNDN);
  mpfr_log(w->l2p, w->l2p, MPFR_RNDN);
  mpfr_div_2ui(w->l2p, w->l2p, 1, MPFR_RNDN); /* log(2π)/2 */
  mpfr_log(w->lp, w->lp, MPFR_RNDN);         /* log π */
}

/* out = lgamma(y), y > 0 exact in w->y (clobbers a, b, c, t). */
static void lg_pos(ws *w, mpfr_t out) {
  mpfr_set_ui(w->c, 1, MPFR_RNDN); /* the product of the shifts */
  mpfr_set(w->t, w->y, MPFR_RNDN);
  while (mpfr_cmp_ui(w->t, 32) < 0) {
    mpfr_mul(w->c, w->c, w->t, MPFR_RNDN);
    mpfr_add_ui(w->t, w->t, 1, MPFR_RNDN);
  }
  /* Stirling at t >= 32: (t - 1/2) log t - t + log(2π)/2 + Σ B_2k / (2k (2k-1) t^(2k-1)) */
  mpfr_log(w->a, w->t, MPFR_RNDN);
  mpfr_sub_d(w->b, w->t, 0.5, MPFR_RNDN);
  mpfr_mul(w->a, w->a, w->b, MPFR_RNDN);
  mpfr_sub(w->a, w->a, w->t, MPFR_RNDN);
  mpfr_add(w->a, w->a, w->l2p, MPFR_RNDN);
  mpfr_ui_div(w->b, 1, w->t, MPFR_RNDN);       /* 1/t */
  mpfr_sqr(out, w->b, MPFR_RNDN);              /* 1/t^2, scratch */
  for (int k = 0; k < 10; k++) {
    mpfr_t q;
    mpfr_init2(q, P);
    mpfr_mul_si(q, w->b, BN[k], MPFR_RNDN);
    mpfr_div_si(q, q, BD[k], MPFR_RNDN);
    mpfr_add(w->a, w->a, q, MPFR_RNDN);
    mpfr_mul(w->b, w->b, out, MPFR_RNDN);
    mpfr_clear(q);
  }
  mpfr_log(w->c, w->c, MPFR_RNDN);
  mpfr_sub(out, w->a, w->c, MPFR_RNDN);
}

/* out = A(x) ≈ lgamma(x). */
static void approx(ws *w, float x, mpfr_t out) {
  if (x > 0) { mpfr_set_flt(w->y, x, MPFR_RNDN); lg_pos(w, out); return; }
  /* x < 0, not an integer: log π - log|sin(π r)| - lgamma(1 - x) */
  mpfr_t s, r;
  mpfr_inits2(P, s, r, (mpfr_ptr)0);
  mpfr_set_flt(r, x, MPFR_RNDN);
  mpfr_round(s, r);
  mpfr_sub(r, r, s, MPFR_RNDN); /* exact */
  mpfr_const_pi(s, MPFR_RNDN);
  mpfr_mul(r, r, s, MPFR_RNDN);
  mpfr_sin(r, r, MPFR_RNDN);
  mpfr_abs(r, r, MPFR_RNDN);
  mpfr_log(r, r, MPFR_RNDN);
  mpfr_set_flt(w->y, x, MPFR_RNDN);
  mpfr_ui_sub(w->y, 1, w->y, MPFR_RNDN); /* exact */
  lg_pos(w, out);
  mpfr_add(out, out, r, MPFR_RNDN);
  mpfr_sub(out, w->lp, out, MPFR_RNDN);
  mpfr_clears(s, r, (mpfr_ptr)0);
}

/* Whether A, widened by b and the error margin, stays off the grid (t scratch). */
static int far(mpfr_t A, mpfr_t t, long ra, long rb) {
  double a = fabs(mpfr_get_d(A, MPFR_RNDN));
  if (a == 0) return 0;
  int ex = ilogb(a);
  int s = ex - 24 < -150 ? -150 : ex - 24;
  mpfr_abs(t, A, MPFR_RNDN);
  mpfr_mul_2si(t, t, -s, MPFR_RNDN);  /* exact */
  mpfr_t q;
  mpfr_init2(q, P);
  mpfr_round(q, t);
  mpfr_sub(t, t, q, MPFR_RNDN);
  double d = fabs(mpfr_get_d(t, MPFR_RNDN)) * ldexp(1.0, s); /* distance to the grid */
  mpfr_clear(q);
  double need = a * (ldexp((double)ra, -52) + 0x1p-80) + ldexp((double)rb, -52) + 0x1p-80;
  return d > need * 1.001;
}

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u > 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  mpfr_set_prec(t, 64);
  mpfr_set_flt(t, w, MPFR_RNDN);
  if (u == 0x7f7fffffu) {
    mpfr_set_ui_2exp(t, 1, 103, MPFR_RNDN);
    mpfr_add_d(t, t, (double)w, MPFR_RNDN); /* the midpoint above FLT_MAX, exact */
  } else {
    float w1 = nextafterf(w, 2 * w + 1);
    mpfr_add_d(t, t, (double)w1, MPFR_RNDN); /* exact */
    mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  }
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

/* The n-th point of the 25-bit grid, exactly. */
static double g25(uint32_t n) {
  uint32_t u = n >> 1;
  if (u >= 0x7f800000u) return 0x1p128;
  float w;
  memcpy(&w, &u, 4);
  if (!(n & 1)) return w;
  double w1 = u == 0x7f7fffffu ? 0x1p128 : (double)nextafterf(w, INFINITY);
  return ((double)w + w1) / 2;
}

/* Whether [lo - b, hi + b], b = (A·hi + B)·2^-52, lies strictly inside one cell n (in *n). */
static int inside(mpfr_t lo, mpfr_t hi, mpfr_t b, mpfr_t t, uint32_t *n, long A, long B) {
  int on1, on2;
  mpfr_mul_ui(b, hi, (unsigned long)A, MPFR_RNDU);
  mpfr_add_ui(b, b, (unsigned long)B, MPFR_RNDU);
  mpfr_mul_2si(b, b, -52, MPFR_RNDU);
  mpfr_set_prec(t, mpfr_get_prec(b));
  mpfr_sub(lo, lo, b, MPFR_RNDD);
  mpfr_add(hi, hi, b, MPFR_RNDU);
  if (mpfr_sgn(lo) <= 0) return 0;
  *n = idx25(lo, t, &on1);
  return idx25(hi, t, &on2) == *n && !on1 && !on2;
}

/* |lgamma x| enclosed: lo = RD, hi = RU of |l| at the precision of lo, hi; the sign of l in *s. */
static void alg(mpfr_t lo, mpfr_t hi, mpfr_t x, int *s) {
  int sg;
  mpfr_lgamma(lo, &sg, x, MPFR_RNDD);
  mpfr_lgamma(hi, &sg, x, MPFR_RNDU);
  *s = mpfr_sgn(lo) < 0 || mpfr_sgn(hi) < 0;
  if (mpfr_sgn(hi) < 0) { mpfr_neg(lo, lo, MPFR_RNDN); mpfr_neg(hi, hi, MPFR_RNDN); mpfr_swap(lo, hi); }
  else if (mpfr_sgn(lo) < 0) { fprintf(stderr, "sign not decided\n"); exit(1); }
}

static int in_domain(uint32_t u) {
  uint32_t a = u & 0x7fffffffu;
  float x; memcpy(&x, &u, 4);
  if (a == 0 || a >= 0x7f800000u) return 0;            /* ±0, inf, NaN */
  if (!(u >> 31)) return u < OVFW && x != 1.0f && x != 2.0f;
  return x != floorf(x);                                 /* the poles */
}

static uint32_t next_chunk = 0, done = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry *found;
static int nfound = 0;
static unsigned long nmpfr = 0;

static void *run(void *arg) {
  (void)arg;
  ws w;
  ws_init(&w);
  mpfr_t x, A, lo, hi, b, t, lo1, hi1, b1, dd;
  mpfr_init2(x, 24);
  mpfr_inits2(P, A, t, (mpfr_ptr)0);
  mpfr_inits2(64, lo, hi, b, (mpfr_ptr)0);
  mpfr_inits2(160, lo1, hi1, b1, dd, (mpfr_ptr)0);
  unsigned long nm = 0;
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= 2 * NCH) break;
    uint32_t c = (ci < NCH) ? ci * CHUNK : 0x80000000u + (ci - NCH) * CHUNK;
    for (uint32_t u = c; u != c + CHUNK; u++) {
      if (!in_domain(u)) continue;
      float xf; memcpy(&xf, &u, 4);
      approx(&w, xf, A);
      long ra, rb;
      ab(xf, &ra, &rb);
      mpfr_set_prec(t, P);
      if (far(A, t, ra, rb)) continue;
      nm++;
      mpfr_set_flt(x, xf, MPFR_RNDN);
      uint32_t n;
      int s;
      alg(lo, hi, x, &s);
      if (inside(lo, hi, b, t, &n, ra, rb)) continue;
      alg(lo1, hi1, x, &s);
      int on1, on2;
      n = idx25(lo1, t, &on1);
      if (idx25(hi1, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
      }
      double l = mpfr_get_d(lo1, MPFR_RNDN);
      /* the distance of |l| to the nearer end of its cell */
      mpfr_sub_d(dd, lo1, g25(n), MPFR_RNDN);
      double d1 = mpfr_get_d(dd, MPFR_RNDN);
      mpfr_d_sub(dd, g25(n + 1), lo1, MPFR_RNDN);
      double d2 = mpfr_get_d(dd, MPFR_RNDN);
      uint32_t n2;
      if (!inside(lo1, hi1, b1, t, &n2, ra, rb)) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound] = (entry){u, n, s, l, d1 < d2 ? d1 : d2};
        nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
    pthread_mutex_lock(&mu);
    done++;
    pthread_mutex_unlock(&mu);
  }
  pthread_mutex_lock(&mu);
  nmpfr += nm;
  pthread_mutex_unlock(&mu);
  mpfr_clears(x, A, lo, hi, b, t, lo1, hi1, b1, dd, w.a, w.b, w.c, w.y, w.t, w.lp, w.l2p,
              (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

/* check N: the error of A against mpfr_lgamma on N random words of the domain and on the words
   around the zeros of lgamma, in units of 2^-90 + 2^-110·|l|. */
static int check(long N) {
  ws w;
  ws_init(&w);
  mpfr_t x, A, L;
  mpfr_init2(x, 24);
  mpfr_inits2(P, A, (mpfr_ptr)0);
  mpfr_init2(L, 200);
  uint64_t st = 88172645463325252ull;
  double worst = 0;
  uint32_t at = 0;
  long n = 0;
  for (long i = 0; i < N + 4000000; i++) {
    uint32_t u;
    if (i < N) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; u = (uint32_t)st; }
    else {
      /* 1e6 words on each side of 1 and 2, then about the zeros in (-10, -2) */
      long k = i - N;
      float x0 = k < 2000000 ? 1.0f : 2.0f;
      memcpy(&u, &x0, 4);
      u += (uint32_t)((k % 2000000) - 1000000);
    }
    if (!in_domain(u)) continue;
    float xf; memcpy(&xf, &u, 4);
    approx(&w, xf, A);
    int sg;
    mpfr_set_flt(x, xf, MPFR_RNDN);
    mpfr_lgamma(L, &sg, x, MPFR_RNDN);
    double l = fabs(mpfr_get_d(L, MPFR_RNDN));
    mpfr_sub(L, L, A, MPFR_RNDN);
    double e = fabs(mpfr_get_d(L, MPFR_RNDN)) / (0x1p-90 + 0x1p-110 * l);
    if (e > worst) { worst = e; at = u; }
    n++;
  }
  /* the zeros in (-10, -2): 2e5 words below and above each sign change */
  for (double t0 = -10.0; t0 < -2.0; t0 += 0x1p-10) {
    float a = (float)t0;
    mpfr_set_flt(x, a, MPFR_RNDN);
    int sg; mpfr_lgamma(L, &sg, x, MPFR_RNDN);
    int s0 = mpfr_sgn(L);
    float b = (float)(t0 + 0x1p-10);
    mpfr_set_flt(x, b, MPFR_RNDN);
    mpfr_lgamma(L, &sg, x, MPFR_RNDN);
    if (mpfr_sgn(L) == s0 || a == floorf(a) || b == floorf(b)) continue;
    uint32_t ua; memcpy(&ua, &a, 4);
    for (uint32_t u = ua - 200000; u != ua + 200000; u++) {
      if (!in_domain(u)) continue;
      float xf; memcpy(&xf, &u, 4);
      approx(&w, xf, A);
      mpfr_set_flt(x, xf, MPFR_RNDN);
      mpfr_lgamma(L, &sg, x, MPFR_RNDN);
      double l = fabs(mpfr_get_d(L, MPFR_RNDN));
      mpfr_sub(L, L, A, MPFR_RNDN);
      double e = fabs(mpfr_get_d(L, MPFR_RNDN)) / (0x1p-90 + 0x1p-110 * l);
      if (e > worst) { worst = e; at = u; }
      n++;
    }
  }
  float xa; memcpy(&xa, &at, 4);
  printf("%ld words: max error %.4f units of 2^-90 + 2^-110|l| at %a (0x%08x)\n", n, worst, xa, at);
  return worst <= 1 ? 0 : 1;
}

int main(int argc, char **argv) {
  float ovf = 0x1.895f1cp121f;
  memcpy(&OVFW, &ovf, 4);
  if (argc == 3 && strcmp(argv[1], "check") == 0) return check(atol(argv[2]));
  int ad = 3; /* the argument index of DUMP */
  if (argc >= 2 && strcmp(argv[1], "reg") == 0) { REG = 1; ad = 2; }
  else if (argc >= 3) {
    R = strtol(argv[1], 0, 10); K = strtol(argv[2], 0, 10);
    if (R < 0 || R > 52 || K < 0 || K > 52) { fprintf(stderr, "R, K must be in [0, 52]\n"); return 2; }
  }
  if (argc < ad || argc > ad + 1 || (!REG && argc < 3)) {
    fprintf(stderr, "usage: tmd_lgammaf_cell reg|R K [DUMP]\n"); return 2;
  }
  found = malloc(sizeof(entry) * MAXE);
  int nt = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : 10;
  if (nt < 1 || nt > 256) nt = 10;
  pthread_t th[256];
  time_t t0 = time(0), last = t0;
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, 0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t d = done; int nf = nfound; unsigned long nm = nmpfr;
    pthread_mutex_unlock(&mu);
    if (d >= 2 * NCH) break;
    struct timespec ts = {1, 0};
    nanosleep(&ts, 0);
    time_t now = time(0);
    if (now - last >= 30) {
      last = now;
      fprintf(stderr, "%u/%u chunks, %d listed, %lds\n", d, (unsigned)(2 * NCH), nf, (long)(now - t0));
      (void)nm;
    }
  }
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN lgammafCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u, %s)%s\n", found[i].x, found[i].n, found[i].s ? "true" : "false",
           i + 1 < nfound ? "," : "");
  printf("-- END lgammafCellNear\n");
  if (argc == ad + 1) {
    FILE *f = fopen(argv[ad], "w");
    for (int i = 0; i < nfound; i++) fprintf(f, "%08x %a %a\n", found[i].x, found[i].l, found[i].d);
    fclose(f);
  }
  fprintf(stderr, "done: %d listed, %lu sent to MPFR, %lds\n", nfound, nmpfr, (long)(time(0) - t0));
  return 0;
}
