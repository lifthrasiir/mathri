/*
 * The table-maker's-dilemma facts behind the correctly rounded binary32 cot, csc and sec
 * (`Mathri.Special.Cot.F32.CR.TMD`, `Mathri.Special.Csc.F32.CR.TMD`, `Mathri.Special.Sec.F32.CR.TMD`), on the 25-bit grid
 * (binary32's values and their midpoints, `Mathri.F32.g25`).
 *
 * Let f = N/D: cot = cos/sin, csc = 1/sin, sec = 1/cos. For every finite binary32 x >= 2^-12 the axiom
 * states that x is listed with the cell n of the grid that holds |f x| (as -n where f x < 0), or that
 * the open cell of |f x| holds every real within
 *     b(x) = 2^-48 |f x| + 2 h(x) (1 + |f x|) / |D x|
 * of it, h(x) = 2^-80 x below 2^20 and 2^-90 from 2^20 on (`Mathri.TMD.tanfH`). For
 * 2^-128 < x < 2^-12, cot and csc only, the margin is one-sided: the cell holds
 *     [f - 2^-49 f, f] for cot,   [f, f + 2^-49 f] for csc.
 *
 * Every such x is decided with MPFR. Within a run of 4096 consecutive words, x steps by a constant d:
 * sin and cos start from mpfr_sin_cos at 256 bits and advance by the addition formulas with sin d and
 * cos d. All values are at most 1 and each step errs by less than 2^-252, so they stay within 2^-239
 * (for x < 2^-12 the terms of sin(x + d) are positive, and the error is relative). |sin x|, |cos x| > 2^-61 for
 * x >= 2^-12, so f is then known to 2^-170 relatively. Its leading 64 bits give the distance to the
 * grid; an x whose distance is not clearly (by a factor 1.01 and 4 units of the last bit) above the
 * margin is decided again from scratch, with 700-bit directed enclosures of f and b. The program
 * stops if an enclosure does not decide.
 *
 *     cc -O2 -o tmd_rcptrigf_cell tools/tmd/tmd_rcptrigf_cell.c -lmpfr -lgmp -lpthread -lm
 *     ./tmd_rcptrigf_cell OUTDIR      writes OUTDIR/{cot,csc,sec}.txt, the lists of the axioms
 */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FIRST 0x00200001u /* the word after 2^-128 */
#define MID 0x39800000u   /* 2^-12 */
#define CUT 0x49800000u   /* 2^20 */
#define INF 0x7f800000u
#define RUN 4096u
#define NT 4
#define MAXE 8192
#define BP 700

enum { COT, CSC, SEC };
static const char *const fname[3] = {"cot", "csc", "sec"};
typedef struct { uint32_t x; int64_t n; } entry;
static entry found[3][MAXE];
static int nfound[3];
static uint64_t decided[3], hard[3];
static uint32_t next_run = FIRST & ~(RUN - 1);
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static void die(int k, uint32_t w, const char *why) {
  fprintf(stderr, "%s 0x%08x: %s\n", fname[k], w, why);
  exit(1);
}

/* The cell n with g25(n) < v < g25(n + 1), or -1 when v is a grid point. v > 0 normal in binary32's
 * exponents, up to and past the largest finite value. */
static int64_t cell(const mpfr_t v) {
  mpfr_t t;
  mpfr_init2(t, 25);
  int inex = mpfr_set(t, v, MPFR_RNDD);
  int64_t n = -1;
  if (inex) {
    long e = mpfr_get_exp(t); /* t = m 2^(e - 25), 2^24 <= m < 2^25 */
    mpfr_mul_2si(t, t, 25 - e, MPFR_RNDN);
    uint64_t m = mpfr_get_ui(t, MPFR_RNDN);
    long q = e - 25 + 151; /* g25 n = (2^24 + n mod 2^24) 2^(n / 2^24 - 151) */
    if (q < 1) { fprintf(stderr, "subnormal result\n"); exit(1); }
    n = ((int64_t)q << 24) + (int64_t)(m - (1u << 24));
  }
  mpfr_clear(t);
  return n;
}

/* Decides (k, w) from scratch. */
static void exact(int k, uint32_t w) {
  mpfr_t x, nl, nh, dl, dh, fl, fh, b, t, l, h;
  mpfr_inits2(BP, x, nl, nh, dl, dh, fl, fh, b, t, l, h, (mpfr_ptr)0);
  mpfr_set_flt(x, u2f(w), MPFR_RNDN);
  /* directed enclosures of |N| and |D| */
  int (*nf)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t) = k == COT ? mpfr_cos : 0;
  int (*df)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t) = k == SEC ? mpfr_cos : mpfr_sin;
  if (nf) {
    nf(nl, x, MPFR_RNDZ); nf(nh, x, MPFR_RNDA);
  } else { mpfr_set_ui(nl, 1, MPFR_RNDN); mpfr_set_ui(nh, 1, MPFR_RNDN); }
  df(dl, x, MPFR_RNDZ); df(dh, x, MPFR_RNDA);
  if (!mpfr_sgn(nl) || !mpfr_sgn(dl)) die(k, w, "a zero");
  int neg = (mpfr_sgn(nl) < 0) != (mpfr_sgn(dl) < 0);
  mpfr_abs(nl, nl, MPFR_RNDN); mpfr_abs(nh, nh, MPFR_RNDN);
  mpfr_abs(dl, dl, MPFR_RNDN); mpfr_abs(dh, dh, MPFR_RNDN);
  mpfr_div(fl, nl, dh, MPFR_RNDD);
  mpfr_div(fh, nh, dl, MPFR_RNDU);
  int64_t n = cell(fl), n2 = cell(fh);
  if (n < 0 || n != n2) die(k, w, "f itself is not decided at this precision");
  if (w >= MID) {
    /* b = 2^-48 f + 2 h (1 + f) / D, upwards */
    mpfr_add_ui(b, fh, 1, MPFR_RNDU);
    mpfr_div(b, b, dl, MPFR_RNDU);
    if (w < CUT) { mpfr_mul(b, b, x, MPFR_RNDU); mpfr_mul_2si(b, b, -79, MPFR_RNDU); }
    else mpfr_mul_2si(b, b, -89, MPFR_RNDU);
    mpfr_mul_2si(t, fh, -48, MPFR_RNDU);
    mpfr_add(b, b, t, MPFR_RNDU);
    mpfr_sub(l, fl, b, MPFR_RNDD);
    mpfr_add(h, fh, b, MPFR_RNDU);
  } else {
    mpfr_mul_2si(b, fh, -49, MPFR_RNDU);
    if (k == COT) { mpfr_sub(l, fl, b, MPFR_RNDD); mpfr_set(h, fh, MPFR_RNDU); }
    else { mpfr_set(l, fl, MPFR_RNDD); mpfr_add(h, fh, b, MPFR_RNDU); }
  }
  int near = mpfr_sgn(l) <= 0 || cell(l) != n || cell(h) != n;
  pthread_mutex_lock(&mu);
  hard[k]++;
  if (near) {
    if (nfound[k] == MAXE) die(k, w, "too many entries");
    found[k][nfound[k]++] = (entry){w, neg ? -n : n};
  }
  pthread_mutex_unlock(&mu);
  mpfr_clears(x, nl, nh, dl, dh, fl, fh, b, t, l, h, (mpfr_ptr)0);
}

/* The leading 64 bits of |f|, truncated. */
static inline uint64_t top(const mpfr_t f) {
  return (uint64_t)f->_mpfr_d[(mpfr_get_prec(f) - 1) / GMP_NUMB_BITS];
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, d, s, c, sd, cd, t1, t2, t3, t4, f;
  mpfr_inits2(256, x, d, s, c, sd, cd, t1, t2, t3, t4, (mpfr_ptr)0);
  mpfr_init2(f, 128);
  uint64_t cnt[3] = {0, 0, 0};
  uint32_t dexp = ~0u;
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t a = next_run;
    if (a < INF) next_run += RUN;
    pthread_mutex_unlock(&mu);
    if (a >= INF) break;
    /* the step of the run: every word of it has the same exponent field */
    uint32_t e = a >> 23;
    if (e != dexp) {
      dexp = e;
      mpfr_set_ui_2exp(d, 1, (long)(e ? e : 1) - 150, MPFR_RNDN);
      mpfr_sin_cos(sd, cd, d, MPFR_RNDN);
    }
    uint32_t w = a < FIRST ? FIRST : a;
    mpfr_set_flt(x, u2f(w), MPFR_RNDN);
    mpfr_sin_cos(s, c, x, MPFR_RNDN);
    for (;; ) {
      int tiny = w < MID;
      double as = fabs(mpfr_get_d(s, MPFR_RNDN)), ac = fabs(mpfr_get_d(c, MPFR_RNDN));
      double h2 = tiny ? 0 : w < CUT ? ldexp((double)u2f(w), -79) : 0x1p-89;
      for (int k = 0; k < 3; k++) {
        if (k == SEC && tiny) continue;
        const mpfr_ptr D = k == SEC ? c : s;
        double ad = k == SEC ? ac : as, an = k == COT ? ac : 1;
        if (k == COT) mpfr_div(f, c, D, MPFR_RNDZ); else mpfr_ui_div(f, 1, D, MPFR_RNDZ);
        /* f in units of the 64th bit: the part below the 25-bit grid has 39 bits */
        uint64_t r = top(f) & ((1ull << 39) - 1);
        double rel = tiny ? 0x1p-49 : 0x1p-48 + h2 * (1 / an + 1 / ad);
        double md = rel * 0x1p64 * 1.01 + 4;
        cnt[k]++;
        if (!(md < 0x1p38) || r < (uint64_t)md || r > (1ull << 39) - 1 - (uint64_t)md) exact(k, w);
      }
      if ((++w & (RUN - 1)) == 0) break;
      mpfr_mul(t1, s, cd, MPFR_RNDN); mpfr_mul(t2, c, sd, MPFR_RNDN);
      mpfr_mul(t3, c, cd, MPFR_RNDN); mpfr_mul(t4, s, sd, MPFR_RNDN);
      mpfr_add(s, t1, t2, MPFR_RNDN); mpfr_sub(c, t3, t4, MPFR_RNDN);
    }
  }
  pthread_mutex_lock(&mu);
  for (int k = 0; k < 3; k++) decided[k] += cnt[k];
  pthread_mutex_unlock(&mu);
  mpfr_clears(x, d, s, c, sd, cd, t1, t2, t3, t4, f, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}

static int cmp(const void *a, const void *b) {
  uint32_t x = ((const entry *)a)->x, y = ((const entry *)b)->x;
  return (x > y) - (x < y);
}

int main(int argc, char **argv) {
  if (argc < 2) return 1;
  if (argc > 2) next_run = (uint32_t)strtoul(argv[2], 0, 0) & ~(RUN - 1); /* a trial from this word on */
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  for (int k = 0; k < 3; k++) {
    char p[4096];
    snprintf(p, sizeof p, "%s/%s.txt", argv[1], fname[k]);
    FILE *o = fopen(p, "w");
    if (!o) return 1;
    qsort(found[k], nfound[k], sizeof(entry), cmp);
    fprintf(o, "-- BEGIN %sfCellNear\n", fname[k]);
    for (int i = 0; i < nfound[k]; i++)
      fprintf(o, "  (0x%08x, %lld)%s\n", found[k][i].x, (long long)found[k][i].n, i + 1 < nfound[k] ? "," : "");
    fprintf(o, "-- END %sfCellNear\n", fname[k]);
    if (fclose(o)) return 1;
    fprintf(stderr, "%s: %llu inputs decided, %llu from scratch, %d listed\n", fname[k],
            (unsigned long long)decided[k], (unsigned long long)hard[k], nfound[k]);
  }
  return 0;
}
