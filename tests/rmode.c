/* The rounding-mode guard: FN and every FN_xL, called in RU, RD and RZ, give the bits they give in
 * RN, on random words and on |x| <= 32, and leave the caller's rounding mode as it was.
 * Build with -DFN=name (-DMATHRI_TEST_F64 for binary64, -DMATHRI_TEST_ARGS2 for a function of two
 * arguments, which gets a second such word) and -frounding-math.
 * Usage: rmode N */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "mathri.h"

#define CAT_(a, b) a##b
#define CAT(a, b) CAT_(a, b)
#ifdef MATHRI_TEST_F64
typedef double T;
typedef uint64_t W;
#define V1 CAT(FN, _x2)
#define V2 CAT(FN, _x4)
#define V3 CAT(FN, _x8)
typedef mathri_f64x2 VT1;
typedef mathri_f64x4 VT2;
typedef mathri_f64x8 VT3;
#else
typedef float T;
typedef uint32_t W;
#define V1 CAT(FN, _x4)
#define V2 CAT(FN, _x8)
#define V3 CAT(FN, _x16)
typedef mathri_f32x4 VT1;
typedef mathri_f32x8 VT2;
typedef mathri_f32x16 VT3;
#endif
#ifdef MATHRI_TEST_ARGS2
#define APPLY(f, a, b) f(a, b)
#else
#define APPLY(f, a, b) ((void)(b), f(a))
#endif
#define STR_(a) #a
#define STR(a) STR_(a)

static const int modes[3] = {FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};
static const char *mname[3] = {"RU", "RD", "RZ"};

static uint64_t seed = 1;
static uint64_t rng(void) {
  uint64_t z = (seed += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}

/* run variant v (0 scalar, 1..3 vector) on x[0..n) (and x2[0..n)) into y */
static void run(int v, const T *x, const T *x2, T *y, long n) {
  switch (v) {
  case 0: for (long i = 0; i < n; i++) y[i] = APPLY(FN, x[i], x2[i]); break;
#define VEC(k, VT, F) \
  case k: for (long i = 0; i < n; i += (long)(sizeof(VT) / sizeof(T))) { \
      VT a, b; memcpy(&a, x + i, sizeof a); memcpy(&b, x2 + i, sizeof b); a = APPLY(F, a, b); \
      memcpy(y + i, &a, sizeof a); } break;
  VEC(1, VT1, V1) VEC(2, VT2, V2) VEC(3, VT3, V3)
  }
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1 << 20;
  n = (n + 15) / 16 * 16;
  T *x = malloc(n * sizeof(T)), *x2 = malloc(n * sizeof(T)), *r = malloc(n * sizeof(T)),
    *y = malloc(n * sizeof(T));
  for (int j = 0; j < 2; j++)
    for (long i = 0; i < n; i++) {
      T *p = j ? &x2[i] : &x[i];
      uint64_t q = rng();
      if (q & 1) { W w = (W)(q >> (64 - 8 * sizeof(W))); memcpy(p, &w, sizeof w); }
      else *p = (T)((double)(q >> 11) * 0x1p-53 * 64.0 - 32.0);
    }
  static const int lanes[4] = {1, sizeof(VT1) / sizeof(T), sizeof(VT2) / sizeof(T),
                               sizeof(VT3) / sizeof(T)};
  int bad = 0;
  run(0, x, x2, r, n);
  for (int v = 0; v < 4; v++)
    for (int m = 0; m < 3; m++) {
      fesetround(modes[m]);
      run(v, x, x2, y, n);
      int kept = fegetround() == modes[m];
      fesetround(FE_TONEAREST);
      long d = 0, first = -1;
      for (long i = 0; i < n; i++)
        if (memcmp(&y[i], &r[i], sizeof(T)) != 0 && !(y[i] != y[i] && r[i] != r[i])) {
          if (first < 0) first = i;
          d++;
        }
      if (d || !kept) {
        bad = 1;
        printf("%s", STR(FN));
        if (v) printf("_x%d", lanes[v]);
        if (!kept) printf(" in %s: the rounding mode was not restored\n", mname[m]);
        else printf(" in %s: %ld of %ld results differ from RN, first at %a\n", mname[m], d, n,
                    (double)x[first]);
      }
    }
  if (!bad) printf("%s: RU, RD, RZ as RN on %ld words, scalar and x%d/x%d/x%d\n", STR(FN), n,
                   lanes[1], lanes[2], lanes[3]);
  return bad;
}
