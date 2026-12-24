/* Exhaustive check of a prototype of exp32.h: every input of its fast range, both signs, in the four
 * rounding modes, against CORE-MATH's correctly rounded function; then the largest relative error
 * of the binary64 kernel on a sample, against libquadmath.
 *
 *     cc -O3 -march=native -ffp-contract=off -frounding-math -DF=expf check.c \
 *        CORE_MATH/src/binary32/exp/expf.c -lquadmath -lm -lpthread
 */
#include <fenv.h>
#include <pthread.h>
#include <quadmath.h>
#include <stdio.h>
#include <stdlib.h>
#include "exp32.h"
#define C2_(a, b) a##b
#define CC(a, b) C2_(a, b)
#ifndef F
#error "-DF=expf, ..."
#endif
float CC(cr_, F)(float);
static float nope(float x) { (void)x; return NAN; }
#define S(f) float slow_##f(float x) { return nope(x); }
S(expf) S(exp2f) S(exp10f) S(expm1f) S(exp2m1f) S(exp10m1f) S(sinhf) S(coshf) S(tanhf)

static __float128 q_expf(__float128 x) { return expq(x); }
static __float128 q_exp2f(__float128 x) { return exp2q(x); }
static __float128 q_exp10f(__float128 x) { return expq(x * M_LN10q); }
static __float128 q_expm1f(__float128 x) { return expm1q(x); }
static __float128 q_exp2m1f(__float128 x) { return expm1q(x * M_LN2q); }
static __float128 q_exp10m1f(__float128 x) { return expm1q(x * M_LN10q); }
static __float128 q_sinhf(__float128 x) { return sinhq(x); }
static __float128 q_coshf(__float128 x) { return coshq(x); }
static __float128 q_tanhf(__float128 x) { return tanhq(x); }

static const int modes[4] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *const nm[4] = {"RN", "RD", "RU", "RZ"};
static int nt = 4;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static unsigned long bad[4], total;
static double worst[4], wx[4];

static void *run(void *a) {
  const unsigned t = (unsigned)(size_t)a;
  unsigned long b[4] = {0}, n = 0;
  double w[4] = {0}, xw[4] = {0};
  for (uint64_t blk = t; blk < 1u << 12; blk += nt)
    for (int m = 0; m < 4; m++) {
      fesetround(modes[m]);
      for (uint32_t i = 0; i < 1u << 20; i++) {
        const uint32_t u = (uint32_t)(blk << 20) + i;
        if (!CC(in_, F)(u)) continue;
        const float x = fb(u);
        const double y = CC(ker_, F)(x);
        if (m == 0) n++;
        if (bf((float)y) != bf(CC(cr_, F)(x))) {
          pthread_mutex_lock(&mu);
          if (b[m]++ < 40) printf("%s %08x y=%a\n", nm[m], u, y);
          pthread_mutex_unlock(&mu);
        }
        if ((u * 2654435761u) >> 20 == 0) {
          fesetround(FE_TONEAREST);
          const __float128 q = CC(q_, F)(x);
          const double e = fabs((double)((y - q) / q));
          if (e > w[m]) w[m] = e, xw[m] = x;
          fesetround(modes[m]);
        }
      }
    }
  pthread_mutex_lock(&mu);
  total += n;
  for (int m = 0; m < 4; m++) {
    bad[m] += b[m];
    if (w[m] > worst[m]) worst[m] = w[m], wx[m] = xw[m];
  }
  pthread_mutex_unlock(&mu);
  return 0;
}
#define STR(x) #x
#define XSTR(x) STR(x)
int main(int c, char **v) {
  if (c > 1) nt = atoi(v[1]);
  pthread_t th[64];
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, run, (void *)(size_t)i);
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  printf("%-9s %lu inputs, wrong RN %lu RD %lu RU %lu RZ %lu; log2 error", XSTR(F), total, bad[0], bad[1], bad[2], bad[3]);
  for (int m = 0; m < 4; m++) printf(" %s %.2f (%g)", nm[m], log2(worst[m]), wx[m]);
  printf("\n");
  return bad[0] || bad[1] || bad[2] || bad[3];
}
