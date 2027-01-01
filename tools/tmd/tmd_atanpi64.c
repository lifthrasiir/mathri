/* Audit of the TMD axioms of the correctly rounded binary64 atanpi, asinpi, acospi and atan2pi
   (Mathri/Atanpi/F64/CR/TMD.lean) and of their strict forms for the interval versions
   (Mathri/Atanpi/F64/IN/TMD.lean), against the hard-to-round cases published by CORE-MATH
   (src/binary64/atanpi/atanpi.wc, asinpi/asinpi.wc, acospi/acospi.wc and atan2pi/atan2pi.wc,
   https://gitlab.inria.fr/core-math/core-math).

   For each input it computes v = f(x) (f(y, x)) with MPFR at 640 bits and the distance d from v to
   the nearest midpoint between consecutive binary64 numbers (with `in`: to the nearest binary64),
   relative to |v|, on the grid of v's binade (2^-1074 below 2^-1022). It prints the closest input
   and exits with 0 iff d > 2^-BITS for every input of the axiom's domain:

     function   BITS (midpoints)   BITS (in)   domain of the strict axiom
     atanpi     119                118         x != 0, ±1; |x| < 2^60
     asinpi     118                117         |x| <= 1; x != 0, ±1
     acospi     120                119         |x| <= 1; x != ±1; |x| >= 2^-60
     atan2pi    224                224         finite nonzero y, x; |y| != |x|; and either
                                               min/max >= 2^-55, or x > 0 and |y| < |x|

   The midpoint axioms hold on the whole domain (finite x, |x| <= 1 for asinpi and acospi; finite
   nonzero y, x for atan2pi). Outside the strict domains the programs decide without an axiom: there
   f is a binary64 or lies within less than 2^-60 (relatively) of one of known side (1/2 for large
   |x| in atanpi and small |x| in acospi; 1/2 or 1 on the clamp of atan2pi).

   The one-argument inputs:
   - every listed x, both signs. The lists were computed by BaCSeL with at least 43 identical bits
     after the round bit, for midpoints and binary64 numbers, so each holds every input within about
     2^-95 relatively, on the ranges their headers name (atanpi and asinpi: 2^-1072 <= |x| < 2^-1019
     and from 2^-54, 2^-53, up; acospi: |x| from about π·2^-55 up);
   - the binades the lists of atanpi and asinpi skip, 2^-1019 <= |x| < 2^-54 (2^-53): there
     f(x) = x/π·(1 + c) with |c| <= x²/3 <= 2^-107.6 (x²/6 for asinpi), and x/π stays normal, so
     the distance of x/π (relative) is the same in every binade as in [2^-1020, 2^-1019), where
     c < 2^-2000. An input of a skipped binade that comes within 2^-BITS must then have x/π within
     2^-BITS + 2^-107.5 < 2^-95 of a boundary, so it is a listed x of [2^-1020, 2^-1019) scaled by a
     power of two. The audit evaluates every such scaled x in every skipped binade;
   - the 16 smallest subnormals, and the 2^20 inputs on each side of the ends of the programs'
     branches, both signs;
   The strict domains also hold inputs the lists stop short of, which need no computation:
   - for acospi with `in`, 2^-60 <= |x| < π·2^-55 (below the list): there
     acospi x lies strictly between 1/2 - 2^-55 and 1/2 + 2^-54, at |x|/π·(1 + c) >= 2^-61.7 from
     1/2, and the binary64 nearest to it are 1/2 - 2^-54, 1/2 and 1/2 + 2^-53;
   - for atanpi with `in`, 0x1.45f306dc9c883p+53 <= |x| < 2^60: 1/2 - atanpi|x| lies in
     (2^-61.7, 2^-55), so the binary64 nearest to atanpi|x| are 1/2 - 2^-54 and 1/2.

   The atan2pi inputs: every listed pair in its eight forms (both orders, every sign); the pairs
   (q·2^s, 2^s) for the x of atanpi.wc (atan2pi is then atanpi q); and the continued-fraction
   convergents p/q of tan(πm)·2^-d for random midpoints and binary64 m in [2^-54, 1) (the tail),
   and of π·m·2^-d for random midpoints and binary64 m below 2^-55, normal and subnormal (the tiny
   range, y/x close to π·m), at random scales, with the neighbours of each pair. No search covers
   every pair; the axiom is used only to prove that the accurate path, which fails rather than
   answer within about 2^-227 of a boundary, does not fail.

     cc -O2 -o tmd_atanpi64 tools/tmd/tmd_atanpi64.c -lmpfr -lgmp
     ./tmd_atanpi64 atanpi core-math/src/binary64/atanpi/atanpi.wc   # prints OK and exits with 0
     ./tmd_atanpi64 in atanpi core-math/src/binary64/atanpi/atanpi.wc
     ./tmd_atanpi64 atan2pi core-math/src/binary64/atan2pi/atan2pi.wc [N [atanpi.wc]]

   N (default 2^16) is the number of random m of each kind for atan2pi.
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>

static int fn, in_mode, BITS;
static mpfr_t X, Yv, F, T, U;
static long n, bad;
static double worst;
static char worstin[128];

static uint64_t b64(double f) { uint64_t u; memcpy(&u, &f, 8); return u; }
static double f64(uint64_t u) { double f; memcpy(&f, &u, 8); return f; }

/* in the domain of the axiom being audited */
static int in_domain(double y, double x) {
  if (!isfinite(x) || !isfinite(y)) return 0;
  double a = fabs(x);
  switch (fn) {
  case 0: return !in_mode || (x != 0 && a != 1 && a < 0x1p60);
  case 1: return a <= 1 && (!in_mode || (x != 0 && a != 1));
  case 2: return a <= 1 && (!in_mode || (a != 1 && a >= 0x1p-60));
  default: {
    if (x == 0 || y == 0) return 0;
    if (!in_mode) return 1;
    double ay = fabs(y), ax = a;
    if (ay == ax) return 0;
    double mn = ay < ax ? ay : ax, mx = ay < ax ? ax : ay;
    /* min/max >= 2^-55, exactly (ldexp rounds down below the normals: conservative) */
    return mn >= ldexp(mx, -55) || (x > 0 && ay < ax);
  }
  }
}

/* the relative distance of F (nonzero) to the nearest boundary, as -log2 */
static double dist(void) {
  long E = mpfr_get_exp(F) - 1;
  if (E < -1022) E = -1022;
  mpfr_abs(T, F, MPFR_RNDN);
  mpfr_mul_2si(T, T, 52 - E, MPFR_RNDN);
  mpfr_frac(T, T, MPFR_RNDN); /* in [0, 1) ulps */
  if (in_mode) {
    mpfr_ui_sub(U, 1, T, MPFR_RNDN);
    mpfr_min(U, U, T, MPFR_RNDN);
  } else {
    mpfr_sub_d(U, T, 0.5, MPFR_RNDN);
    mpfr_abs(U, U, MPFR_RNDN);
  }
  if (mpfr_zero_p(U)) return 1e9;
  mpfr_mul_2si(U, U, E - 52, MPFR_RNDN);
  mpfr_div(U, U, F, MPFR_RNDN);
  mpfr_abs(U, U, MPFR_RNDN);
  return -log2(mpfr_get_d(U, MPFR_RNDN));
}

static void check(double y, double x) {
  if (!in_domain(y, x)) return;
  mpfr_set_d(X, x, MPFR_RNDN);
  switch (fn) {
  case 0: mpfr_atanpi(F, X, MPFR_RNDN); break;
  case 1: mpfr_asinpi(F, X, MPFR_RNDN); break;
  case 2: mpfr_acospi(F, X, MPFR_RNDN); break;
  default: mpfr_set_d(Yv, y, MPFR_RNDN); mpfr_atan2pi(F, Yv, X, MPFR_RNDN);
  }
  if (mpfr_zero_p(F)) return; /* f = 0: a binary64, outside the strict domains */
  n++;
  double t = dist();
  if (t > worst) {
    worst = t;
    if (fn == 3) snprintf(worstin, sizeof worstin, "(%a, %a)", y, x);
    else snprintf(worstin, sizeof worstin, "%a", x);
  }
  if (t >= BITS) {
    bad++;
    if (bad <= 20) printf("within 2^-%d: (%a, %a) (2^-%.3f)\n", BITS, y, x, t);
  }
}

static void check1(double x) { check(0, x); check(0, -x); }

static void around(double c) {
  double lo = c, hi = c;
  check1(c);
  for (int i = 0; i < 1 << 20; i++) {
    lo = nextafter(lo, 0); hi = nextafter(hi, INFINITY);
    check1(lo); check1(hi);
  }
}

static uint64_t st = 0x5eed;
static uint64_t rnd64(void) {
  uint64_t z = (st += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

static void check8(double y, double x) {
  for (int s = 0; s < 4; s++) {
    double sy = s & 1 ? -1 : 1, sx = s & 2 ? -1 : 1;
    check(sy * y, sx * x);
    check(sy * x, sx * y);
  }
}

/* the convergents p/q of b·2^-d (b > 0 in mpfr), each as pairs y = k·p·2^(s+d), x = k·q·2^s with
   k·p, k·q in [2^52, 2^53), x of sign sx, and their neighbours */
static void convergents(mpfr_t b, double sx, int smin, int srange) {
  mpfr_t t, a;
  mpfr_init2(t, mpfr_get_prec(b));
  mpfr_init2(a, mpfr_get_prec(b));
  int d = (int)mpfr_get_exp(b) - (int)(rnd64() % 2);
  mpfr_mul_2si(t, b, -d, MPFR_RNDN); /* in [1/2, 2) */
  unsigned __int128 p0 = 0, q0 = 1, p1 = 1, q1 = 0;
  for (int it = 0; it < 100; it++) {
    mpfr_floor(a, t);
    if (mpfr_cmp_ui(a, 1u << 30) > 0) break;
    uint64_t aq = mpfr_get_ui(a, MPFR_RNDZ);
    mpfr_sub(t, t, a, MPFR_RNDN);
    unsigned __int128 p2 = aq * p1 + p0, q2 = aq * q1 + q0;
    if (q2 >= ((unsigned __int128)1 << 53) || p2 >= ((unsigned __int128)1 << 54)) break;
    uint64_t p = (uint64_t)p2, q = (uint64_t)q2;
    uint64_t mx = p > q ? p : q, mn = p < q ? p : q;
    if (mn > 0) {
      uint64_t klo = ((1ull << 52) + mn - 1) / mn, khi = ((1ull << 53) - 1) / mx;
      if (klo <= khi) {
        uint64_t k = klo + rnd64() % (khi - klo + 1);
        int s = smin + (int)(rnd64() % (uint64_t)srange);
        double y = ldexp((double)(k * p), s + d), x = sx * ldexp((double)(k * q), s);
        if (y != 0 && x != 0 && isfinite(y) && isfinite(x)) {
          check(y, x); check(-y, x);
          check(f64(b64(y) + 1), x); check(f64(b64(y) - 1), x);
          check(y, f64(b64(x) + 1)); check(y, f64(b64(x) - 1));
        }
      }
    }
    p0 = p1; q0 = q1; p1 = p2; q1 = q2;
    if (mpfr_zero_p(t)) break;
    mpfr_ui_div(t, 1, t, MPFR_RNDN);
  }
  mpfr_clears(t, a, (mpfr_ptr)0);
}

/* random m: a midpoint (exact = 0) or a binary64 (exact = 1) between the words lo and hi */
static void rand_m(mpfr_t m, uint64_t lo, uint64_t hi, int exact) {
  uint64_t w = lo + rnd64() % (hi - lo);
  mpfr_set_d(m, f64(w), MPFR_RNDN);
  if (!exact) {
    mpfr_t t;
    mpfr_init2(t, 64);
    mpfr_set_d(t, f64(w + 1), MPFR_RNDN);
    mpfr_add(m, m, t, MPFR_RNDN);
    mpfr_mul_2si(m, m, -1, MPFR_RNDN);
    mpfr_clear(t);
  }
}

static void atan2pi_families(long N, const char *atanpi_wc) {
  mpfr_t m, b, pi;
  mpfr_inits2(640, m, b, pi, (mpfr_ptr)0);
  mpfr_const_pi(pi, MPFR_RNDN);
  for (int exact = 0; exact < 2; exact++)
    for (long i = 0; i < N; i++) {
      /* the tail: atan2pi = m for y/x = tan(πm), m in [2^-54, 1) */
      rand_m(m, 0x3c90000000000000u, 0x3ff0000000000000u, exact);
      double sx = mpfr_cmp_d(m, 0.5) < 0 ? 1 : -1;
      mpfr_tanpi(b, m, MPFR_RNDN);
      mpfr_abs(b, b, MPFR_RNDN);
      convergents(b, sx, -900, 1700);
      /* the tiny range: atan2pi ≈ y/(πx) = m for m < 2^-55, normal or subnormal (or below) */
      if (rnd64() % 4 == 0) {
        uint64_t k = rnd64() % 64 + 1; /* a few subnormal midpoints/values: k·2^-1075 */
        mpfr_set_ui_2exp(m, exact ? 2 * k : 2 * k + 1, -1075, MPFR_RNDN);
      } else
        rand_m(m, 0x0010000000000000u, 0x3c80000000000000u, exact);
      mpfr_mul(b, m, pi, MPFR_RNDN);
      convergents(b, 1, -600, 1200);
    }
  if (atanpi_wc) {
    FILE *f = fopen(atanpi_wc, "r");
    if (!f) { perror(atanpi_wc); exit(2); }
    char line[256];
    while (fgets(line, sizeof line, f)) {
      char *h = strchr(line, '#');
      if (h) *h = 0;
      char *end;
      double q = strtod(line, &end);
      if (end == line || !isfinite(q) || q == 0) continue;
      int s = (int)(rnd64() % 1200) - 600;
      double y = ldexp(q, s), x = ldexp(1, s);
      if (y != 0 && isfinite(y)) check8(y, x);
    }
    fclose(f);
  }
  mpfr_clears(m, b, pi, (mpfr_ptr)0);
}

int main(int argc, char **argv) {
  in_mode = argc >= 2 && strcmp(argv[1], "in") == 0;
  argv += in_mode; argc -= in_mode;
  if (argc < 3) {
    fprintf(stderr, "usage: %s [in] atanpi|asinpi|acospi|atan2pi FILE.wc [N [atanpi.wc]]\n",
            argv[0]);
    return 2;
  }
  static const char *names[] = {"atanpi", "asinpi", "acospi", "atan2pi"};
  static const int bits_mid[] = {119, 118, 120, 224}, bits_in[] = {118, 117, 119, 224};
  for (fn = 0; fn < 4 && strcmp(argv[1], names[fn]); fn++) {}
  if (fn == 4) { fprintf(stderr, "unknown function %s\n", argv[1]); return 2; }
  BITS = in_mode ? bits_in[fn] : bits_mid[fn];
  mpfr_init2(X, 53);
  mpfr_init2(Yv, 53);
  mpfr_inits2(640, F, T, U, (mpfr_ptr)0);
  FILE *in = fopen(argv[2], "r");
  if (!in) { perror(argv[2]); return 2; }
  char line[512];
  double scaled[4096];
  int nscaled = 0;
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    if (fn == 3) {
      if (*end != ',') continue;
      double xx = strtod(end + 1, NULL);
      check8(x, xx);
    } else {
      check1(x);
      double a = fabs(x);
      if (fn < 2 && a >= 0x1p-1020 && a < 0x1p-1019 && nscaled < 4096) scaled[nscaled++] = a;
    }
  }
  fclose(in);
  if (fn < 2) {
    /* the skipped binades: the listed x of [2^-1020, 2^-1019) scaled into each */
    int top = fn == 0 ? -54 : -53;
    for (int i = 0; i < nscaled; i++)
      for (int e = -1019; e < top; e++) check1(ldexp(scaled[i], e + 1020));
    for (uint64_t k = 1; k <= 16; k++) check1(f64(k));
  }
  if (fn == 0) { around(1.0); around(0x1p-54); around(0x1p-27); around(0x1.45f306dc9c883p+53); }
  if (fn == 1) {
    around(1.0); around(0.5); around(0x1.6a09e667f3bcdp-1); around(0x1p-26); around(0x1p-53);
  }
  if (fn == 2) {
    around(1.0); around(0.5); around(0x1.6a09e667f3bcdp-1); around(0x1p-26);
    around(0x1.921fb54442d18p-54); around(0x1.921fb54442d18p-53);
  }
  if (fn == 3) atan2pi_families(argc > 3 ? atol(argv[3]) : 1 << 16, argc > 4 ? argv[4] : NULL);
  printf("%s%s: %ld inputs\n", in_mode ? "in " : "", names[fn], n);
  printf("closest: %s, 2^-%.3f·|f|\n", worstin, worst);
  printf("%s: every input is farther than 2^-%d·|f| from a %s\n", bad ? "FAIL" : "OK", BITS,
         in_mode ? "binary64" : "midpoint");
  return bad != 0;
}
