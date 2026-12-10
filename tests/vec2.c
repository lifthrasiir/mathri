/* The SPMD versions of a function of two arguments (FN_xLANES) against the scalar FN, bit for bit
 * (any NaN matching any NaN), on pairs of words: every pair of special words, random pairs, pairs of
 * close exponents and pairs of small words. Build with -DFN=name -DLANES=L (-DMATHRI_TEST_F64 for
 * binary64, -DMATHRI_TEST_IN for an interval version, both ends compared). Usage: vec2 [N] */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "mathri.h"

#define CAT_(a, b) a##b
#define CAT(a, b) CAT_(a, b)
#define CAT3(a, b, c) CAT(CAT(a, b), c)
#define STR_(a) #a
#define STR(a) STR_(a)
#ifdef MATHRI_TEST_F64
typedef double T;
typedef uint64_t W;
typedef CAT3(mathri_f64x, LANES, ) VT;
#define EXP 0x7ff0000000000000u
#define SMALL 0x001fffffffffffffu
static const W special[] = {0, 0x8000000000000000u, 1, 0x000fffffffffffffu, 0x0010000000000000u,
                            0x3ff0000000000000u, 0x7fefffffffffffffu, 0x7ff0000000000000u,
                            0xfff0000000000000u, 0x7ff8000000000000u, 0x7ff0000000000001u,
                            0x5fefffffffffffffu, 0x2000000000000000u};
#else
typedef float T;
typedef uint32_t W;
typedef CAT3(mathri_f32x, LANES, ) VT;
#define EXP 0x7f800000u
#define SMALL 0x00ffffffu
static const W special[] = {0, 0x80000000u, 1, 0x007fffffu, 0x00800000u, 0x3f800000u, 0x7f7fffffu,
                            0x7f800000u, 0xff800000u, 0x7fc00000u, 0x7f800001u, 0x5f7fffffu,
                            0x1f800000u};
#endif
#define NSP (sizeof special / sizeof *special)
#ifdef MATHRI_TEST_IN
/* the results of an interval version */
#ifdef MATHRI_TEST_F64
typedef mathri_f64_in TE;
typedef CAT3(mathri_f64x, LANES, _in) VTE;
#else
typedef mathri_f32_in TE;
typedef CAT3(mathri_f32x, LANES, _in) VTE;
#endif
#endif
#define VFN CAT3(FN, _x, LANES)

static uint64_t seed = 1;
static uint64_t rng(void) {
  uint64_t z = (seed += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}
static W word(void) { return (W)(rng() >> (64 - 8 * sizeof(W))); }
static T val(W w) { T t; memcpy(&t, &w, sizeof t); return t; }
static W bits(T t) { W w; memcpy(&w, &t, sizeof w); return w; }

static long nbad, ntest;

static void cmp(T s, T r, T x, T y, int i, const char *end) {
  if (bits(s) != bits(r) && !(s != s && r != r) && nbad++ < 10)
    printf("%s_x%d(%a, %a) lane %d%s: %a, scalar %a\n", STR(FN), LANES, (double)x, (double)y, i,
           end, (double)r, (double)s);
}

/* one vector of pairs (a[i], b[i]) */
static void check(const W *a, const W *b) {
  T x[LANES], y[LANES], r[LANES];
  for (int i = 0; i < LANES; i++) x[i] = val(a[i]), y[i] = val(b[i]);
  VT vx, vy;
  memcpy(&vx, x, sizeof vx);
  memcpy(&vy, y, sizeof vy);
#ifdef MATHRI_TEST_IN
  VTE vr = VFN(vx, vy);
  T h[LANES];
  memcpy(r, &vr.lo, sizeof vr.lo);
  memcpy(h, &vr.hi, sizeof vr.hi);
  for (int i = 0; i < LANES; i++) {
    TE s = FN(x[i], y[i]);
    ntest++;
    cmp(s.lo, r[i], x[i], y[i], i, " lo");
    cmp(s.hi, h[i], x[i], y[i], i, " hi");
  }
#else
  VT vr = VFN(vx, vy);
  memcpy(r, &vr, sizeof vr);
  for (int i = 0; i < LANES; i++) {
    T s = FN(x[i], y[i]);
    ntest++;
    cmp(s, r[i], x[i], y[i], i, "");
  }
#endif
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1 << 20;
  W a[LANES], b[LANES];
  int k = 0;
  for (unsigned i = 0; i < NSP; i++)
    for (unsigned j = 0; j < NSP; j++) {
      a[k] = special[i], b[k] = special[j];
      if (++k == LANES) check(a, b), k = 0;
    }
  for (long m = 0; m < n; m++) {
    for (int i = 0; i < LANES; i++) {
      W u = word(), v = word();
      switch (rng() % 4) {
      case 0: break;                                      /* random */
      case 1: v = (u & EXP) ^ (v & ~EXP); break;          /* the same exponent */
      case 2: v = u + (v & 0xffff) - 0x8000; break;       /* neighbours */
      default: u &= SMALL, v &= SMALL; break;             /* subnormal and tiny */
      }
      a[i] = u, b[i] = v;
    }
    check(a, b);
  }
  printf("%s_x%d: %ld lanes, %ld differ from the scalar\n", STR(FN), LANES, ntest, nbad);
  return nbad != 0;
}
