/*
 * The table-maker's-dilemma fact behind `mathri_exp2m1f_cr` (docs/exp2m1f.md), decided with MPFR
 * for every binary32 x with -25 < x < 128, x ≠ 0, that is no integer at or below 53 (where
 * 2^x - 1 is a binary64, which the program computes exactly): f(x) = 2^x - 1 enclosed in [lo, hi]
 * at 128 bits (the neighbours of its rounding to nearest).
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when some point of the grid lies within
 * b(x) = 2^-M(x)·|f(x)| of |f(x)|, and |f(x)| lies strictly between the points n and n + 1.
 * M(x) = MT for |x| < 2^-7 and MM otherwise.
 *
 *   cc -O2 -o tmd_exp2m1f_cell tools/tmd/tmd_exp2m1f_cell.c -lmpfr -lgmp -lpthread
 *   ./tmd_exp2m1f_cell MT MM | diff - <(sed -n '/^-- BEGIN exp2m1fCellNear/,/^-- END exp2m1fCellNear/p' Mathri/Exp2m1/F32/CR/TMD.lean)
 *
 * With a third argument S, stderr gets, for every x with a grid point within 2^-S·|f(x)|, the
 * word and -log2 of the relative distance, in steps of 1/4 (a histogram to choose MT and MM).
 *
 * At an integer x from 54 to 127, 2^x - 1 is exact at 128 bits and lies within 2^-x·|f(x)| of the
 * grid point 2^x: such an x is always listed, with the cell below 2^x.
 *
 * A double-double evaluation of f(x) (relative error below 2^-95) sends to MPFR only the x whose
 * f(x) lies within 2^-K·|f(x)|·(1 + 2^-20) + 2^-80·|f(x)| of the grid, K the smallest of the
 * margins asked for; every other x has its cell decided with room to spare (`-DNOFILTER` sends every
 * x to MPFR, to check that the filter changes nothing). Progress goes to stderr, as lines
 * `progress F elapsed T` every 1/64 of the inputs or 30 s. `TMD_CHUNKS=a:b` in the environment
 * restricts the run to the chunks a .. b - 1 of 2^16 words (positive words first), for tests.
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef NT
#define NT 10
#endif
#define MAXE 65536
#define WHI 0x43000000u  /* 128: the positive words 1 .. WHI - 1 */
#define WLO 0xc1c80000u  /* -25: the negative words 0x80000001 .. WLO - 1 */
#define CHUNK (1u << 16)
#define NPOS ((WHI + CHUNK - 1) / CHUNK)
#define NNEG ((WLO - 0x80000000u + CHUNK - 1) / CHUNK)

typedef struct { uint32_t x, y; } entry;

static long margT = 0, margM = 0, smarg = 0;
static double kmin;

/* The index n of the greatest point of the 25-bit grid at or below v > 0, with *on set when v is
 * that point; t is scratch. */
static uint32_t idx25(mpfr_t v, mpfr_t t, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD);
  uint32_t u;
  memcpy(&u, &w, 4);
  if (u >= 0x7f7fffffu) { fprintf(stderr, "beyond the grid\n"); exit(1); }
  float w1 = nextafterf(w, 2 * w + 1);
  mpfr_set_flt(t, w, MPFR_RNDN);
  mpfr_add_d(t, t, (double)w1, MPFR_RNDN);
  mpfr_div_2ui(t, t, 1, MPFR_RNDN);
  int c = mpfr_cmp(v, t);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u + (c >= 0);
}

/* whether [lo - hi·2^-k, hi + hi·2^-k] lies strictly inside the cell n (k may be fractional) */
static int inside(mpfr_t lo, mpfr_t hi, double k, uint32_t n, mpfr_t b, mpfr_t g, mpfr_t t) {
  int o1, o2;
  mpfr_set_d(t, exp2(-k), MPFR_RNDU);
  mpfr_mul(b, hi, t, MPFR_RNDU);
  mpfr_sub(g, lo, b, MPFR_RNDD);
  if (idx25(g, t, &o1) != n || o1) return 0;
  mpfr_add(g, hi, b, MPFR_RNDU);
  return idx25(g, t, &o2) == n && !o2;
}

/* ---- double-double ---- */
typedef struct { double h, l; } dd;
static dd two_sum(double a, double b) { double s = a + b, bb = s - a; return (dd){s, (a - (s - bb)) + (b - bb)}; }
static dd fast_sum(double a, double b) { double s = a + b; return (dd){s, b - (s - a)}; }
static dd two_prod(double a, double b) { double p = a * b; return (dd){p, fma(a, b, -p)}; }
static dd dd_add(dd a, dd b) {
  dd s = two_sum(a.h, b.h), t = two_sum(a.l, b.l);
  s.l += t.h; s = fast_sum(s.h, s.l); s.l += t.l; return fast_sum(s.h, s.l);
}
static dd dd_mul(dd a, dd b) { dd p = two_prod(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return fast_sum(p.h, p.l); }
static dd dd_mul_d(dd a, double b) { dd p = two_prod(a.h, b); p.l += a.l * b; return fast_sum(p.h, p.l); }
static dd dd_of(mpfr_t v, mpfr_t t) {
  double h = mpfr_get_d(v, MPFR_RNDN);
  mpfr_sub_d(t, v, h, MPFR_RNDN);
  return (dd){h, mpfr_get_d(t, MPFR_RNDN)};
}
static dd TAB[64], LN2, FAC[16]; /* 2^(j/64), log 2, 1/i! */
#define NFAC 14
static void dd_init(void) {
  mpfr_t v, t; mpfr_inits2(256, v, t, (mpfr_ptr)0);
  for (int j = 0; j < 64; j++) { mpfr_set_ui(v, j, MPFR_RNDN); mpfr_div_ui(v, v, 64, MPFR_RNDN); mpfr_exp2(v, v, MPFR_RNDN); TAB[j] = dd_of(v, t); }
  mpfr_const_log2(v, MPFR_RNDN); LN2 = dd_of(v, t);
  mpfr_set_ui(v, 1, MPFR_RNDN);
  for (int i = 1; i <= NFAC; i++) { mpfr_div_ui(v, v, i, MPFR_RNDN); FAC[i] = dd_of(v, t); }
  mpfr_clears(v, t, (mpfr_ptr)0);
}
/* 2^x - 1 in double-double, for a binary32 x with -25 < x < 128 */
static dd dd_exp2m1(float xf) {
  double x = xf, k = nearbyint(x * 64), r = x - k / 64; /* exact, |r| <= 1/128 */
  int ki = (int)k, e = ki >= 0 ? ki / 64 : -((-ki + 63) / 64), j = ki - 64 * e;
  dd t = dd_mul_d(LN2, r), p = FAC[NFAC];
  for (int i = NFAC - 1; i >= 1; i--) p = dd_add(FAC[i], dd_mul(t, p));
  dd E = dd_mul(t, p); /* e^t - 1 = 2^r - 1 */
  if (ki == 0) return E;
  dd B = dd_add(TAB[j], dd_mul(TAB[j], E)); /* 2^(j/64)·2^r */
  B.h = ldexp(B.h, e); B.l = ldexp(B.l, e);
  return dd_add(B, (dd){-1, 0});
}
/* whether |v| (double-double) is farther than its relative margin m (and a slack) from the grid */
static int far(dd v, double m) {
  if (v.h < 0) { v.h = -v.h; v.l = -v.l; }
  int E = ilogb(v.h);
  if (v.l < 0 && v.h == ldexp(1, E)) E--;
  double sp = ldexp(1, (E < -126 ? -126 : E) - 24);
  double g = nearbyint(v.h / sp) * sp;
  double d = fabs((v.h - g) + v.l);
  if (d > sp / 2) d = sp - d;
  return d > v.h * (m * (1 + 0x1p-20) + 0x1p-80);
}

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static double t0, lastt;
static uint32_t ndone = 0, lastn = 0, c_lo = 0, c_hi = NPOS + NNEG;

static uint32_t next_chunk = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[MAXE];
static int nfound = 0;

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, lo, hi, b, t, g;
  mpfr_inits2(128, x, lo, hi, b, t, g, (mpfr_ptr)0);
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t ci = c_lo + next_chunk++;
    pthread_mutex_unlock(&mu);
    if (ci >= c_hi) break;
    uint32_t c, e;
    if (ci < NPOS) {
      c = ci * CHUNK; e = c + CHUNK < WHI ? c + CHUNK : WHI;
      if (c == 0) c = 1;
    } else {
      c = 0x80000000u + (ci - NPOS) * CHUNK; e = c + CHUNK < WLO ? c + CHUNK : WLO;
      if (c == 0x80000000u) c++;
    }
    for (uint32_t u = c; u < e; u++) {
      float xf; memcpy(&xf, &u, 4);
      if (xf == floorf(xf) && xf <= 53) continue;
      int isint = xf == floorf(xf);
#ifndef NOFILTER
      if (!isint && far(dd_exp2m1(xf), kmin)) continue;
#endif
      mpfr_set_flt(x, xf, MPFR_RNDN); /* exact */
      /* RN at 128 bits, and its neighbours around it: f(x) lies strictly between them; at an
         integer from 54 up, f(x) itself */
      int ex = mpfr_exp2m1(lo, x, MPFR_RNDN);
      mpfr_set(hi, lo, MPFR_RNDN);
      if (ex == 0) {
        if (!isint) { fprintf(stderr, "exact at 0x%08x\n", u); exit(1); }
      } else {
        mpfr_nextbelow(lo);
        mpfr_nextabove(hi);
      }
      if (xf < 0) { mpfr_neg(t, lo, MPFR_RNDN); mpfr_neg(lo, hi, MPFR_RNDN); mpfr_set(hi, t, MPFR_RNDN); }
      int on1, on2;
      uint32_t n = idx25(lo, t, &on1);
      if (idx25(hi, t, &on2) != n || on1 || on2) {
        fprintf(stderr, "cell not decided at 0x%08x\n", u); exit(1);
      }
      if (smarg && !inside(lo, hi, smarg, n, b, g, t)) {
        double d = smarg;
        while (d < 100 && !inside(lo, hi, d, n, b, g, t)) d += 0.25;
        fprintf(stderr, "0x%08x %.2f\n", u, d);
      }
      long marg = (u & 0x7fffffffu) < 0x3c000000u ? margT : margM;
      if (!inside(lo, hi, marg, n, b, g, t)) {
        pthread_mutex_lock(&mu);
        if (nfound >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
        found[nfound].x = u; found[nfound].y = n; nfound++;
        pthread_mutex_unlock(&mu);
      }
    }
    pthread_mutex_lock(&mu);
    ndone++;
    double tn = now();
    if (ndone - lastn >= (c_hi - c_lo + 63) / 64 || tn - lastt >= 30 || ndone == c_hi - c_lo) {
      fprintf(stderr, "progress %.4f elapsed %.0f\n", (double)ndone / (c_hi - c_lo), tn - t0);
      lastn = ndone; lastt = tn;
    }
    pthread_mutex_unlock(&mu);
  }
  mpfr_clears(x, lo, hi, b, t, g, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc < 3 || argc > 4) {
    fprintf(stderr, "usage: tmd_exp2m1f_cell MT MM [S]\n"); return 2;
  }
  margT = strtol(argv[1], 0, 10);
  margM = strtol(argv[2], 0, 10);
  if (argc == 4) smarg = strtol(argv[3], 0, 10);
  long k = margT < margM ? margT : margM;
  if (smarg && smarg < k) k = smarg;
  kmin = ldexp(1, (int)-k);
  const char *ch = getenv("TMD_CHUNKS");
  if (ch) sscanf(ch, "%u:%u", &c_lo, &c_hi);
  dd_init();
  t0 = lastt = now();
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  qsort(found, nfound, sizeof found[0], cmp);
  printf("-- BEGIN exp2m1fCellNear\n");
  for (int i = 0; i < nfound; i++)
    printf("  (0x%08x, %u)%s\n", found[i].x, found[i].y, i + 1 < nfound ? "," : "");
  printf("-- END exp2m1fCellNear\n");
  return 0;
}
