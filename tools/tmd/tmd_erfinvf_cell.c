/*
 * The table-maker's-dilemma facts behind `mathri_erfinvf_cr`, `mathri_erfcinvf_cr` and
 * `mathri_ndtrif_cr` (docs/erfinv.md), decided for every binary32 x of the domain:
 *
 *   erfinvf    0 < x < 1             (odd: the negative words are those of |x|)
 *   erfcinvf   0 < x < 2, x != 1     (where the result is 0)
 *   ndtrif     0 < x < 1, x != 1/2   (as well)
 *
 * On the grid of binary32 values and midpoints (the 25-bit grid, whose n-th point is
 * `Mathri.F32.g25 n`), x is listed with n exactly when the interval [f - b, f + b], f = |f(x)|,
 * b = 2^-50 f, does not lie strictly between the points n and n + 1, where f lies strictly between
 * them.
 *
 * Every x is first approximated by y, the binary64 `mathri_erfinv_p2`, `mathri_erfcinv_p2` or
 * `mathri_ndtri_p3` in round-to-nearest, within 2^-49 f by a theorem without axiom
 * (`Mathri.Special.Erfinv.F64.P2.Gen.p2`, ...). Where no grid point lies within 2^-47 y of y, none lies
 * within b of f. Elsewhere MPFR decides, with no use of y but as a start: Newton's method on erf or
 * erfc at 200 bits gives Y, and f is enclosed in [Y (1 - 2^-100), Y (1 + 2^-100)] by the signs of
 * erf or erfc minus its argument at the two ends (MPFR's correct rounding at 400 bits; the program
 * stops if a sign is wrong or unclear). The interval widened by b is compared with the grid.
 *
 *   tools/runcap.py python3 tools/mini_emit.py build/mini Erfinv Erfcinv Ndtri
 *   cc -O2 -march=native -ffp-contract=off -std=c99 -Ibuild/mini -o tmd_erfinvf_cell \
 *     tools/tmd/tmd_erfinvf_cell.c build/ext/mini/fma/libmathri.a -lmpfr -lgmp -lpthread -lm
 *   ./tmd_erfinvf_cell erfinvf | diff - <(sed -n '/^-- BEGIN erfinvfCellNear/,/^-- END erfinvfCellNear/p' \
 *     Mathri/Special/Erfinv/F32/CR/TMD.lean)
 *
 * (the library is what tools/check_ext.py --c build/mini compiles). `./tmd_erfinvf_cell erfinvf N`
 * decides N random words with MPFR alone and compares. NTHREADS sets the threads (default 4); about
 * 10 s on 4 cores for each function.
 */
#define _DEFAULT_SOURCE
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"

#define MAXE 65536
#define CHUNK (1u << 18)

typedef struct { uint32_t x, n; int neg; double f; } entry;
static entry ents[MAXE];
static int nents;
static uint64_t ncand;
static uint32_t whi, wskip, next_w = 1;
static int fun;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

static float f_of(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t u_of(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static uint64_t b_of(double f) { uint64_t u; memcpy(&u, &f, 8); return u; }

static double approx(float x) {
  return fabs(fun == 0 ? mathri_erfinv_p2(x) : fun == 1 ? mathri_erfcinv_p2(x) : mathri_ndtri_p3(x));
}

/* Whether some grid point may lie within 2^-47 y of y. */
static int near(double y) {
  if (y >= 0x1p-126) {
    uint64_t r = b_of(y) & 0xfffffff; /* the grid is every 2^28 words */
    return r <= 64 || r >= 0x10000000 - 64;
  }
  double q = y * 0x1p150; /* exact: the grid is the integers */
  return fabs(q - rint(q)) <= q * 0x1p-46;
}

/* The index n of the greatest grid point at or below v > 0, with *on set when v is that point. */
static uint32_t idx25(mpfr_t v, int *on) {
  float w = mpfr_get_flt(v, MPFR_RNDD), w1 = nextafterf(w, INFINITY);
  double m = ((double)w + (double)w1) / 2; /* exact */
  int c = mpfr_cmp_d(v, m);
  *on = c == 0 || mpfr_cmp_d(v, (double)w) == 0;
  return 2 * u_of(w) + (c >= 0);
}

/* The sign of y - g(t): odd: g = erf^-1, by erf(y) - t; else g = erfc^-1, by t - erfc(y). */
static int side(const mpfr_t y, const mpfr_t t, int odd) {
  mpfr_t e;
  mpfr_init2(e, 400);
  int s;
  if (odd) { mpfr_erf(e, y, MPFR_RNDN); s = mpfr_cmp(e, t); }
  else { mpfr_erfc(e, y, MPFR_RNDN); s = mpfr_cmp(t, e); }
  /* the ends are 2^-100 apart from the root, far beyond the rounding of e */
  mpfr_clear(e);
  return s > 0 ? 1 : s < 0 ? -1 : 0;
}

/* Decide x with MPFR; add it to the list if it belongs there. */
static int decide(float x, int store, uint32_t *cell) {
  mpfr_t t, y, d, e, c, lo, hi, b;
  mpfr_inits2(400, t, y, d, e, c, lo, hi, b, (mpfr_ptr)0);
  mpfr_set_flt(t, x, MPFR_RNDN);
  int neg = 0, odd;
  if (fun == 2) mpfr_mul_2ui(t, t, 1, MPFR_RNDN); /* Phi^-1 x = -sqrt(2) erfc^-1(2x) */
  if (fun == 0) odd = x <= 0.5f;
  else {
    odd = mpfr_cmp_d(t, 0.5) >= 0 && mpfr_cmp_d(t, 1.5) <= 0;
    neg = mpfr_cmp_ui(t, 1) > 0;
  }
  if (fun == 0) { if (!odd) mpfr_ui_sub(t, 1, t, MPFR_RNDN); }
  else if (odd) { mpfr_ui_sub(t, 1, t, MPFR_RNDN); mpfr_abs(t, t, MPFR_RNDN); }
  else if (neg) mpfr_ui_sub(t, 2, t, MPFR_RNDN);
  if (fun == 2) neg = !neg;
  /* |f| = g(t), g = erf^-1 (odd) or erfc^-1, times sqrt(2) for ndtrif */
  double y0 = approx(x);
  mpfr_set_d(y, y0, MPFR_RNDN);
  if (fun == 2) { mpfr_sqrt_ui(c, 2, MPFR_RNDN); mpfr_div(y, y, c, MPFR_RNDN); }
  mpfr_const_pi(c, MPFR_RNDN);
  mpfr_sqrt(c, c, MPFR_RNDN);
  mpfr_div_2ui(c, c, 1, MPFR_RNDN);
  for (int i = 0; i < 4; i++) {
    mpfr_sqr(d, y, MPFR_RNDN);
    mpfr_exp(d, d, MPFR_RNDN);
    mpfr_mul(d, d, c, MPFR_RNDN);
    if (odd) { mpfr_erf(e, y, MPFR_RNDN); mpfr_sub(e, t, e, MPFR_RNDN); }
    else { mpfr_erfc(e, y, MPFR_RNDN); mpfr_sub(e, e, t, MPFR_RNDN); }
    mpfr_mul(d, d, e, MPFR_RNDN);
    mpfr_add(y, y, d, MPFR_RNDN);
  }
  mpfr_mul_2si(d, y, -100, MPFR_RNDU);
  mpfr_sub(lo, y, d, MPFR_RNDD);
  mpfr_add(hi, y, d, MPFR_RNDU);
  if (side(lo, t, odd) >= 0 || side(hi, t, odd) <= 0) {
    fprintf(stderr, "%08x: not enclosed\n", u_of(x));
    exit(1);
  }
  if (fun == 2) {
    mpfr_sqrt_ui(c, 2, MPFR_RNDD); mpfr_mul(lo, lo, c, MPFR_RNDD);
    mpfr_sqrt_ui(c, 2, MPFR_RNDU); mpfr_mul(hi, hi, c, MPFR_RNDU);
  }
  int on1, on2, on3, on4;
  uint32_t n1 = idx25(lo, &on1), n2 = idx25(hi, &on2);
  if (n1 != n2 || on1 || on2) { fprintf(stderr, "%08x: f not inside a cell at 2^-100\n", u_of(x)); exit(1); }
  double fd = mpfr_get_d(lo, MPFR_RNDN);
  mpfr_mul_2si(b, hi, -50, MPFR_RNDU);
  mpfr_sub(lo, lo, b, MPFR_RNDD);
  mpfr_add(hi, hi, b, MPFR_RNDU);
  uint32_t m1 = idx25(lo, &on3), m2 = idx25(hi, &on4);
  int listed = !(m1 == m2 && !on3 && !on4);
  if (cell) *cell = n1;
  if (listed && store) {
    pthread_mutex_lock(&mu);
    if (nents == MAXE) { fprintf(stderr, "too many\n"); exit(1); }
    ents[nents++] = (entry){u_of(x), n1, neg, fd};
    pthread_mutex_unlock(&mu);
  }
  mpfr_clears(t, y, d, e, c, lo, hi, b, (mpfr_ptr)0);
  return listed;
}

static void *work(void *arg) {
  (void)arg;
  uint64_t c = 0;
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t a = next_w, z = whi - a < CHUNK ? whi : a + CHUNK;
    next_w = z;
    pthread_mutex_unlock(&mu);
    if (a >= whi) break;
    for (uint32_t w = a; w < z; w++) {
      if (w == wskip) continue;
      float x = f_of(w);
      if (near(approx(x))) { c++; decide(x, 1, NULL); }
    }
  }
  pthread_mutex_lock(&mu);
  ncand += c;
  pthread_mutex_unlock(&mu);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t x = ((const entry *)a)->x, y = ((const entry *)b)->x;
  return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
  static const char *const names[3] = {"erfinvf", "erfcinvf", "ndtrif"};
  fun = argc > 1 && !strcmp(argv[1], names[0]) ? 0 : argc > 1 && !strcmp(argv[1], names[1]) ? 1 : 2;
  if (argc < 2 || strcmp(argv[1], names[fun])) { fprintf(stderr, "usage: %s erfinvf|erfcinvf|ndtrif [N]\n", argv[0]); return 2; }
  whi = fun == 1 ? 0x40000000u : 0x3f800000u; /* the words 1 .. whi - 1 */
  wskip = fun == 1 ? 0x3f800000u : fun == 2 ? 0x3f000000u : 0;
  if (argc > 2) {
    uint64_t s = 1;
    long bad = 0, n = atol(argv[2]);
    for (long i = 0; i < n; i++) {
      s = s * 6364136223846793005u + 1442695040888963407u;
      uint32_t w = 1 + (uint32_t)((s >> 32) % (whi - 1)), k;
      if (w == wskip) continue;
      float x = f_of(w);
      int l = decide(x, 0, &k);
      double y = approx(x);
      if (l && !near(y)) { printf("%08x: listed, missed\n", w); bad++; }
      mpfr_t v; int on;
      mpfr_init2(v, 53); mpfr_set_d(v, y, MPFR_RNDN);
      if (!near(y) && idx25(v, &on) != k) { printf("%08x: another cell\n", w); bad++; }
      mpfr_clear(v);
    }
    printf("%ld words, %ld bad\n", n, bad);
    return bad != 0;
  }
  int nt = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : 4;
  if (nt < 1 || nt > 256) nt = 4;
  pthread_t th[256];
  for (int i = 0; i < nt; i++) pthread_create(&th[i], NULL, work, NULL);
  for (int i = 0; i < nt; i++) pthread_join(th[i], NULL);
  qsort(ents, (size_t)nents, sizeof *ents, cmp);
  printf("-- BEGIN %sCellNear\n", names[fun]);
  for (int i = 0; i < nents; i++) printf("  (0x%08x, %u)%s\n", ents[i].x, ents[i].n, i + 1 < nents ? "," : "");
  printf("-- END %sCellNear\n", names[fun]);
  fprintf(stderr, "%u words, %llu decided by MPFR, %d listed\n", whi - 1 - (wskip != 0), (unsigned long long)ncand, nents);
  return 0;
}
