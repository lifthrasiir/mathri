/*
 * The table-maker's-dilemma facts behind the binary32 sind, cosd and tand
 * (`Mathri.TMD.sindf_tmd`, `cosdf_tmd` and `tandf_tmd` in Mathri/Special/Deg/F32/CR/TMD.lean).
 *
 * For every binary32 a with 0 < a < 2^39 where f(a) is finite and nonzero (a not a multiple of 180
 * for sind, not 90 more than one for cosd, not a multiple of 90 for tand), the axiom states one of:
 *   - a is listed with w, and RN(f(a)) is the binary32 word w;
 *   - a is not listed, and RN(f(a) - b) = RN(f(a) + b), where, with θ = πa/180,
 *       sind: b = 25·2^-54 |sin θ| + 2^-189,
 *       cosd: b = 25·2^-54 |cos θ| + 2^-189,
 *       tand: b = 2^-48 |tan θ| + 2·2^-189 (1 + |tan θ|) / |cos θ|.
 * RN is binary32 rounding to nearest, ties to even, subnormals included.
 *
 * Each run of 4096 consecutive words a0 + k·d (one binade) starts from MPFR's sin and cos of a0 and
 * of d degrees at 191 bits, and goes on by the addition theorems at 191 bits (MPFR is fastest just below a
 * multiple of 64). Below 1 degree nothing cancels: 4096 steps leave a relative error below 2^-175.
 * From there on the error is below 2^-175 absolutely, and |sin| and |cos| are at least 2^-26 off the
 * exact points: below 2^-149 relatively. The enclosure below uses 2^-100. The last value of each run
 * is also compared with MPFR's own.
 *
 * A quick test on the leading 64 bits of f(a) comes first (`far`): b and the enclosure's error are
 * together less than 2^-22 ulp, so f(a) is no hard case when it lies 2^-20 ulp or more from every
 * binary32 and from every midpoint. All the others are decided with MPFR's directed roundings, and a
 * listed value is MPFR's, computed directly at 256 bits.
 *
 *   cc -O2 -o tmd_dif tools/tmd/tmd_dif.c -lmpfr -lgmp -lpthread -lm
 *   ./tmd_dif > tmd_dif.txt
 *   diff <(sed -n '/^-- BEGIN FNHard/,/^-- END FNHard/p' tmd_dif.txt) \
 *        <(sed -n '/^-- BEGIN FNHard/,/^-- END FNHard/p' Mathri/Special/Deg/F32/CR/TMD.lean)
 *
 * for FN = sindf, cosdf and tandf. The same run also decides the strict fact behind `mathri_FN_in`
 * (tools/tmd/tmd_in.h): a is listed in `FNInHard` with the words of RD(f(a)) and RU(f(a)) exactly when
 * some binary32 lies within the same b of f(a). Left out are the points where f(a) is 0, ±1/2, ±1
 * or a pole (its rational values), and a < 2^-7 for cosd, where the program takes its own path.
 */
#include <math.h>
#include <pthread.h>

#include "tmd_in.h"

#define HI 0x53000000u /* 2^39 */
#define NT 4
#define MAXE 4096
#define RUN 4096u

typedef struct { uint32_t x, y, z; } entry;
enum { SIN, COS, TAN };
static const char *const names[3] = {"sindf", "cosdf", "tandf"};
static uint32_t next_run = 0;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static entry found[2][3][MAXE];
static int nfound[2][3];
static unsigned long ndone[2][3];

static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

/* The points left out, bit in_mode·3 + fn. */
static unsigned skips(uint32_t u, float a) {
  if (u == 0) return 63;
  unsigned m = u < 0x3c000000u ? 1u << (3 + COS) : 0;
  if (a < 30 || a != (float)(int64_t)a) return m;
  int r = (int)((int64_t)a % 180);
  if (r == 0) m |= 1u << SIN | 1u << TAN | 7u << 3;
  if (r == 90) m |= 1u << COS | 1u << TAN | 7u << 3;
  if (r == 30 || r == 150) m |= 1u << (3 + SIN);
  if (r == 60 || r == 120) m |= 1u << (3 + COS);
  if (r == 45 || r == 135) m |= 1u << (3 + TAN);
  return m;
}

static void add(int in, int fn, uint32_t x, uint32_t y, uint32_t z) {
  pthread_mutex_lock(&mu);
  int n = nfound[in][fn]++;
  if (n >= MAXE) { fprintf(stderr, "too many\n"); exit(1); }
  found[in][fn][n].x = x; found[in][fn][n].y = y; found[in][fn][n].z = z;
  pthread_mutex_unlock(&mu);
}

/* f(a) directly. */
static void direct(int fn, mpfr_t y, mpfr_t x, float a) {
  mpfr_set_flt(x, a, MPFR_RNDN);
  if (fn == SIN) mpfr_sinu(y, x, 360, MPFR_RNDN);
  else if (fn == COS) mpfr_cosu(y, x, 360, MPFR_RNDN);
  else mpfr_tanu(y, x, 360, MPFR_RNDN);
}

/* The leading 64 bits of v's significand. */
static inline uint64_t top(const mpfr_t v) { return v->_mpfr_d[(mpfr_get_prec(v) - 1) / 64]; }

/* Whether v, given to 2^-63 relatively, is at least 2^-20 ulp from every binary32 and every midpoint.
   |v| = m·2^(e-64), and an ulp is 2^(e-24), or 2^-149 below 2^-126. */
static inline int far(const mpfr_t v) {
  uint64_t m = top(v);
  long e = mpfr_get_exp(v), s = e >= -125 ? 40 : -85 - e; /* |v| = m·2^-s ulp */
  uint64_t f = s < 64 ? m << (64 - s) : s < 80 ? m >> (s - 64) : 0; /* the fraction of an ulp */
  f <<= 1; /* the distance to both grids at once: the fraction of half an ulp */
  return f - (1ull << 45) < (uint64_t)-(1ll << 46);
}

static void *run(void *arg) {
  (void)arg;
  mpfr_t x, s, c, sd, cd, s2, c2, t, w;
  mpfr_inits2(191, x, s, c, sd, cd, s2, c2, t, (mpfr_ptr)0);
  mpfr_init2(w, 256);
  mpfr_t v, m, b, e, lo, hi, q;
  mpfr_t s1, c1; /* s and c rounded, for the quotient */
  mpfr_inits2(127, v, m, b, e, lo, hi, q, s1, c1, (mpfr_ptr)0);
  uint32_t lastexp = ~0u;
  for (;;) {
    pthread_mutex_lock(&mu);
    uint32_t u0 = next_run;
    if (u0 < HI) next_run += RUN;
    pthread_mutex_unlock(&mu);
    if (u0 >= HI) break;
    uint32_t ex = u0 >> 23;
    if (ex != lastexp) {
      mpfr_set_ui_2exp(x, 1, (ex ? (int)ex : 1) - 150, MPFR_RNDN);
      mpfr_sinu(sd, x, 360, MPFR_RNDN);
      mpfr_cosu(cd, x, 360, MPFR_RNDN);
      lastexp = ex;
    }
    mpfr_set_flt(x, u2f(u0), MPFR_RNDN);
    mpfr_sinu(s, x, 360, MPFR_RNDN);
    mpfr_cosu(c, x, 360, MPFR_RNDN);
    unsigned long n[2][3] = {{0}};
    for (uint32_t k = 0;; k++) {
      uint32_t u = u0 + k;
      float a = u2f(u);
      unsigned sk = skips(u, a);
      for (int fn = 0; fn < 3; fn++) {
        unsigned skf = sk >> fn & 9;
        if (skf == 9) continue;
        n[0][fn] += !(skf & 1);
        n[1][fn] += !(skf & 8);
        mpfr_ptr f = fn == SIN ? s : fn == COS ? c : v;
        if (fn == TAN) {
          mpfr_set(s1, s, MPFR_RNDN);
          mpfr_set(c1, c, MPFR_RNDN);
          mpfr_div(v, s1, c1, MPFR_RNDN);
        }
        if (k == RUN - 1) { /* the drift, against MPFR's own value */
          direct(fn, w, x, a);
          mpfr_sub(t, f, w, MPFR_RNDN);
          if (!mpfr_zero_p(t) && mpfr_get_exp(t) > mpfr_get_exp(w) - 120) {
            fprintf(stderr, "drift at 0x%08x\n", u); exit(1);
          }
        }
        if (far(f)) continue;
        mpfr_abs(m, f, MPFR_RNDU);
        mpfr_mul_2si(e, m, -100, MPFR_RNDU); /* the enclosure's half-width */
        mpfr_sub(lo, f, e, MPFR_RNDD);
        mpfr_add(hi, f, e, MPFR_RNDU);
        mpfr_add(m, m, e, MPFR_RNDU);
        if (fn != TAN) {
          mpfr_mul_ui(b, m, 25, MPFR_RNDU);
          mpfr_mul_2si(b, b, -54, MPFR_RNDU);
          mpfr_set_ui_2exp(e, 1, -189, MPFR_RNDU);
        } else {
          mpfr_mul_2si(b, m, -48, MPFR_RNDU);
          mpfr_add_ui(m, m, 1, MPFR_RNDU);
          mpfr_mul_2si(e, m, -188, MPFR_RNDU);
          mpfr_abs(q, c, MPFR_RNDD);
          mpfr_mul_d(q, q, 1 - 0x1p-40, MPFR_RNDD);
          mpfr_div(e, e, q, MPFR_RNDU);
        }
        mpfr_add(b, b, e, MPFR_RNDU);
        if (!(skf & 8)) {
          uint32_t rd, ru;
          if (in_hard(lo, hi, 0, b, q, u, &rd, &ru)) add(1, fn, u, rd, ru);
        }
        if (!(skf & 1)) {
          mpfr_sub(lo, lo, b, MPFR_RNDD);
          mpfr_add(hi, hi, b, MPFR_RNDU);
          if (in_f2u(mpfr_get_flt(lo, MPFR_RNDN)) != in_f2u(mpfr_get_flt(hi, MPFR_RNDN))) {
            direct(fn, w, x, a);
            add(0, fn, u, in_f2u(mpfr_get_flt(w, MPFR_RNDN)), 0);
          }
        }
      }
      if (k == RUN - 1) break;
      mpfr_mul(s2, s, cd, MPFR_RNDN);
      mpfr_mul(t, c, sd, MPFR_RNDN);
      mpfr_add(s2, s2, t, MPFR_RNDN);
      mpfr_mul(c2, c, cd, MPFR_RNDN);
      mpfr_mul(t, s, sd, MPFR_RNDN);
      mpfr_sub(c2, c2, t, MPFR_RNDN);
      mpfr_swap(s, s2);
      mpfr_swap(c, c2);
    }
    pthread_mutex_lock(&mu);
    for (int i = 0; i < 6; i++) ndone[i / 3][i % 3] += n[i / 3][i % 3];
    pthread_mutex_unlock(&mu);
  }
  mpfr_clears(x, s, c, sd, cd, s2, c2, t, w, v, m, b, e, lo, hi, q, s1, c1, (mpfr_ptr)0);
  mpfr_free_cache();
  return NULL;
}

static int cmp(const void *a, const void *b) {
  uint32_t p = ((const entry *)a)->x, q = ((const entry *)b)->x;
  return (p > q) - (p < q);
}

int main(int argc, char **argv) {
  if (argc > 1) next_run = strtoul(argv[1], 0, 0) & -RUN; /* a part, to try the program */
  pthread_t th[NT];
  for (int i = 0; i < NT; i++) pthread_create(&th[i], 0, run, 0);
  for (int i = 0; i < NT; i++) pthread_join(th[i], 0);
  for (int in = 0; in < 2; in++)
    for (int fn = 0; fn < 3; fn++) {
      entry *f = found[in][fn];
      int n = nfound[in][fn];
      qsort(f, n, sizeof f[0], cmp);
      printf("-- BEGIN %s%s\n", names[fn], in ? "InHard" : "Hard");
      for (int i = 0; i < n; i++) {
        const char *sep = i + 1 < n ? "," : "";
        if (in) printf("  (0x%08x, 0x%08x, 0x%08x)%s\n", f[i].x, f[i].y, f[i].z, sep);
        else printf("  (0x%08x, 0x%08x)%s\n", f[i].x, f[i].y, sep);
      }
      printf("-- END %s%s\n", names[fn], in ? "InHard" : "Hard");
      fprintf(stderr, "%s%s: %lu inputs decided, %d listed\n", names[fn], in ? "_in" : "", ndone[in][fn], n);
    }
  return 0;
}
