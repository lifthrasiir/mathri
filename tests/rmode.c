/* The rounding-mode guard: FN and every FN_xL, called in RU, RD and RZ, give the bits they give in
 * RN, on random words and on |x| <= 32, and leave the caller's rounding mode as it was.
 * Build with -DFN=name (-DMATHRI_TEST_F64 for binary64, -DMATHRI_TEST_ARGS2 for a function of two
 * arguments, which gets a second such word; -DMATHRI_TEST_INT with it for a float or double and a
 * long long, which gets an integer; -DMATHRI_TEST_IN for an interval version, both ends compared)
 * and -frounding-math. With -DMATHRI_TEST_DIR (a function correctly rounded in every mode,
 * tests/exhaustive_dir.c) every FN_xL gives in each mode the bits of FN in that mode, and FN differs
 * from RN on some words of each directed mode. With -DMATHRI_TEST_ANY as well (a function proved
 * in every mode, without the guard, whose results may or may not differ from RN) only the first.
 * Usage: rmode N */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "mathri.h"

/* NV: the scalar function and the SPMD versions the target has (mathri.h); with
   -DMATHRI_TEST_SCALAR, the scalar function alone (its SPMD versions run another program) */
#if defined(MATHRI_TEST_SCALAR)
#define NV 1
#elif defined(MATHRI_VEC512)
#define NV 4
#elif defined(MATHRI_VEC256)
#define NV 3
#else
#define NV 2
#endif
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
#ifdef MATHRI_TEST_IN
/* R: a result, two words of T (lo, hi); VR the vector one */
#ifdef MATHRI_TEST_F64
typedef mathri_f64_in R;
typedef mathri_f64x2_in VR1;
typedef mathri_f64x4_in VR2;
typedef mathri_f64x8_in VR3;
#else
typedef mathri_f32_in R;
typedef mathri_f32x4_in VR1;
typedef mathri_f32x8_in VR2;
typedef mathri_f32x16_in VR3;
#endif
#define NE 2
#else
typedef T R;
typedef VT1 VR1;
typedef VT2 VR2;
typedef VT3 VR3;
#define NE 1
#endif
#ifdef MATHRI_TEST_INT
/* the second argument: an integer, IVT the vector of as many */
typedef long long T2;
#ifdef MATHRI_TEST_F64
typedef mathri_i64x2 IVT1;
typedef mathri_i64x4 IVT2;
typedef mathri_i64x8 IVT3;
#else
typedef mathri_i64x4 IVT1;
typedef mathri_i64x8 IVT2;
typedef mathri_i64x16 IVT3;
#endif
#else
typedef T T2;
typedef VT1 IVT1;
typedef VT2 IVT2;
typedef VT3 IVT3;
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

/* run variant v (0 scalar, 1..3 vector) on x[0..n) (and x2[0..n)) into y (for an interval version,
   the lo into y[0..n) and the hi into y[n..2n)) */
static void run(int v, const T *x, const T2 *x2, T *y, long n) {
  switch (v) {
  case 0: for (long i = 0; i < n; i++) { R r = APPLY(FN, x[i], x2[i]); memcpy(y + i, &r, sizeof(T));
#ifdef MATHRI_TEST_IN
      memcpy(y + n + i, (T *)&r + 1, sizeof(T));
#endif
    } break;
#ifdef MATHRI_TEST_IN
#define STORE(r) memcpy(y + i, &r.lo, sizeof r.lo); memcpy(y + n + i, &r.hi, sizeof r.hi);
#else
#define STORE(r) memcpy(y + i, &r, sizeof r);
#endif
#define VEC(k, VT, BT, VR, F) \
  case k: for (long i = 0; i < n; i += (long)(sizeof(VT) / sizeof(T))) { \
      VT a; BT b; memcpy(&a, x + i, sizeof a); memcpy(&b, x2 + i, sizeof b); VR r = APPLY(F, a, b); \
      STORE(r) } break;
  VEC(1, VT1, IVT1, VR1, V1)
#ifdef MATHRI_VEC256
  VEC(2, VT2, IVT2, VR2, V2)
#endif
#ifdef MATHRI_VEC512
  VEC(3, VT3, IVT3, VR3, V3)
#endif
  }
}

int main(int argc, char **argv) {
  long n = argc > 1 ? atol(argv[1]) : 1 << 20;
  n = (n + 15) / 16 * 16;
  T *x = malloc(n * sizeof(T)), *r = malloc(NE * n * sizeof(T)), *y = malloc(NE * n * sizeof(T));
  T2 *x2 = malloc(n * sizeof(T2));
  for (int j = 0; j < 2; j++)
    for (long i = 0; i < n; i++) {
      uint64_t q = rng();
#ifdef MATHRI_TEST_INT
      /* an integer: of 64 random bits, or small */
      if (j) { x2[i] = q & 1 ? (long long)q : (long long)(q >> 1) % 64; continue; }
#endif
      T *p = j ? (T *)&x2[i] : &x[i];
      if (q & 1) { W w = (W)(q >> (64 - 8 * sizeof(W))); memcpy(p, &w, sizeof w); }
      else *p = (T)((double)(q >> 11) * 0x1p-53 * 64.0 - 32.0);
    }
  static const int lanes[4] = {1, sizeof(VT1) / sizeof(T), sizeof(VT2) / sizeof(T),
                               sizeof(VT3) / sizeof(T)};
  int bad = 0;
  run(0, x, x2, r, n);
#ifdef MATHRI_TEST_DIR
  /* the scalar results in each mode, which the SPMD versions must match */
  T *rm[3];
  for (int m = 0; m < 3; m++) {
    rm[m] = malloc(NE * n * sizeof(T));
    fesetround(modes[m]);
    run(0, x, x2, rm[m], n);
    fesetround(FE_TONEAREST);
    long d = 0;
    for (long i = 0; i < NE * n; i++) d += memcmp(&rm[m][i], &r[i], sizeof(T)) != 0;
#ifndef MATHRI_TEST_ANY
    if (d == 0) {
      bad = 1;
      printf("%s in %s: every result as in RN\n", STR(FN), mname[m]);
    }
#else
    (void)d;
#endif
  }
#endif
  for (int v = 0; v < NV; v++)
    for (int m = 0; m < 3; m++) {
#ifdef MATHRI_TEST_DIR
      const T *ref = rm[m];
      if (v == 0) continue;
#else
      const T *ref = r;
#endif
      fesetround(modes[m]);
      run(v, x, x2, y, n);
      int kept = fegetround() == modes[m];
      fesetround(FE_TONEAREST);
      long d = 0, first = -1;
      for (long i = 0; i < NE * n; i++)
        if (memcmp(&y[i], &ref[i], sizeof(T)) != 0 && !(y[i] != y[i] && ref[i] != ref[i])) {
          if (first < 0) first = i % n;
          d++;
        }
      if (d || !kept) {
        bad = 1;
        printf("%s", STR(FN));
        if (v) printf("_x%d", lanes[v]);
        if (!kept) printf(" in %s: the rounding mode was not restored\n", mname[m]);
        else printf(" in %s: %ld of %ld results differ from %s, first at %a\n", mname[m], d, n,
#ifdef MATHRI_TEST_DIR
                    "the scalar function's",
#else
                    "RN",
#endif
                    (double)x[first]);
      }
    }
  char vs[32] = "";
  for (int v = 1; v < NV; v++)
    snprintf(vs + strlen(vs), sizeof vs - strlen(vs), "%sx%d", v > 1 ? "/" : "", lanes[v]);
#if defined MATHRI_TEST_ANY
  if (!bad) printf("%s: RU, RD, RZ without the guard on %ld words, %s as the scalar\n", STR(FN), n, vs);
#elif defined MATHRI_TEST_DIR
  if (!bad) printf("%s: RU, RD, RZ directed on %ld words, %s as the scalar\n", STR(FN), n, vs);
#else
  if (!bad) printf("%s: RU, RD, RZ as RN on %ld words, scalar and %s\n", STR(FN), n, vs);
#endif
  return bad;
}
