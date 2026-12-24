/*
 * Tests of tests/proto/atrig32.c against CORE-MATH in round-to-nearest:
 *   atrig32_test FUNC            every binary32 word (asinf acosf asinpif acospif atanf atanpif)
 *   atrig32_test FUNC N SEED     N random pairs of a mix of distributions (atan2f atan2pif)
 * Build and run: tests/proto/atrig32.sh.
 */
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define F1(f) extern float proto_##f(float), cr_##f(float);
#define F2(f) extern float proto_##f(float, float), cr_##f(float, float);
F1(asinf) F1(acosf) F1(asinpif) F1(acospif) F1(atanf) F1(atanpif) F2(atan2f) F2(atan2pif)
extern long proto_slow_calls;

typedef float (*fn1)(float);
typedef float (*fn2)(float, float);
static const struct { const char *n; fn1 p, r; } T1[] = {
#define E(f) {#f, proto_##f, cr_##f}
  E(asinf), E(acosf), E(asinpif), E(acospif), E(atanf), E(atanpif)};
static const struct { const char *n; fn2 p, r; } T2[] = {E(atan2f), E(atan2pif)};

static uint32_t w(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
static int differ(float a, float b) { return w(a) != w(b) && !(isnan(a) && isnan(b)); }

static int nt = 4;
static fn1 p1, r1;
static fn2 p2, r2;
static uint64_t total, seed;
static uint32_t next;
static long bad;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

static void *run1(void *z) {
  (void)z;
  for (;;) {
    uint32_t c = __atomic_fetch_add(&next, 1, __ATOMIC_RELAXED);
    if (c >= 1u << 12) return 0;
    for (uint32_t i = 0; i < 1u << 20; i++) {
      float x = f(c << 20 | i), a = p1(x), b = r1(x);
      if (differ(a, b)) {
        pthread_mutex_lock(&mu);
        if (bad++ < 40) printf("  %08x %a: %a, expected %a\n", w(x), x, a, b);
        pthread_mutex_unlock(&mu);
      }
    }
  }
}

static uint64_t rng(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}
static void *run2(void *z) {
  uint64_t s = seed * 1000003 + (uint64_t)(uintptr_t)z * 0x123456789abcdefu;
  for (uint64_t i = 0; i < total / nt; i++) {
    uint64_t r = rng(&s), q = rng(&s);
    uint32_t a = (uint32_t)r, b = (uint32_t)(r >> 32);
    switch (i & 7) {
    case 0: break;                                                   /* any words */
    case 1: b = (a & 0x7f800000) | (b & 0x807fffff); break;          /* the same binade */
    case 2: b = a ^ (b & 0x8000000f); break;                         /* ratios near 1 */
    case 3: a = (a & 0x80ffffff) | 0x3f000000; b = (b & 0x80ffffff) | 0x3f000000; break;
    case 4: a = (a & 0x80000fff) | 0x40000000; b = (b & 0x80ffffff) | 0x3f000000; break;
    default: { /* exponents up to 27 apart */
      uint32_t e = 30 + q % 190, g = e + (q >> 32) % 55 - 27;
      a = (a & 0x807fffff) | e << 23; b = (b & 0x807fffff) | g << 23; }
    }
    float y = f(a), x = f(b), u = p2(y, x), v = r2(y, x);
    if (differ(u, v)) {
      pthread_mutex_lock(&mu);
      if (bad++ < 40) printf("  %08x %08x (%a, %a): %a, expected %a\n", a, b, y, x, u, v);
      pthread_mutex_unlock(&mu);
    }
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  if (getenv("NTHREADS")) nt = atoi(getenv("NTHREADS"));
  void *(*run)(void *) = 0;
  for (unsigned i = 0; i < sizeof T1 / sizeof *T1; i++)
    if (!strcmp(argv[1], T1[i].n)) p1 = T1[i].p, r1 = T1[i].r, run = run1;
  for (unsigned i = 0; i < sizeof T2 / sizeof *T2; i++)
    if (!strcmp(argv[1], T2[i].n)) p2 = T2[i].p, r2 = T2[i].r, run = run2;
  if (!run) return 2;
  total = argc > 2 ? strtoull(argv[2], 0, 0) : 100000000;
  seed = argc > 3 ? strtoull(argv[3], 0, 0) : 1;
  pthread_t t[64];
  for (int i = 0; i < nt; i++) pthread_create(t + i, 0, run, (void *)(uintptr_t)i);
  for (int i = 0; i < nt; i++) pthread_join(t[i], 0);
  printf("%s: %ld wrong", argv[1], bad);
  if (run == run2) printf(" of %llu, %ld slow calls", (unsigned long long)total, proto_slow_calls);
  printf("\n");
  return bad != 0;
}
