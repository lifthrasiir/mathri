/* The function under test in the exhaustive harnesses: FN, or with -DLANES=L the SPMD FN_xL.
 *
 * A harness walks the indexes k < NV (NV a multiple of LANES) and asks for the input index v_at(k)
 * and the result eval_at(b, k).  The L lanes of a call take the indexes k0 + l (k0 a multiple of L)
 * transposed: lane l takes v = l * NV/L + k0/L, so every index is the lane of exactly one call and
 * the lanes of a call lie far apart (different signs and exponents: they mostly take different
 * branches).  Before including this file the harness defines NV and `uint32_t word_of(uint64_t v)`,
 * the input word of an index (word 0 for the padding indexes, which it skips).
 * With -DMATHRI_TEST_RMODE=<FE_UPWARD, FE_DOWNWARD or FE_TOWARDZERO> (and -frounding-math) the function
 * runs in that rounding mode, and the harness around it in round-to-nearest.
 */
#ifndef LANES
#define LANES 1
#endif

#ifdef MATHRI_TEST_RMODE
#include <fenv.h>
#define LANES_IN_MODE(T, e) \
  ({ fesetround(MATHRI_TEST_RMODE); T lanes_r_ = (e); fesetround(FE_TONEAREST); lanes_r_; })
#else
#define LANES_IN_MODE(T, e) (e)
#endif

static float lanes_f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t v_at(uint64_t k) { return (k % LANES) * (NV / LANES) + k / LANES; }

#if LANES == 1
typedef struct { int unused; } evalbuf;
static float eval_at(evalbuf *b, uint64_t k) { (void)b; return LANES_IN_MODE(float, FN(lanes_f(word_of(k)))); }
#else
#define LANES_CAT2(a, b) a##b
#define LANES_CAT(a, b) LANES_CAT2(a, b)
#define FNV LANES_CAT(FN, LANES_CAT(_x, LANES))
#define VT LANES_CAT(mathri_f32x, LANES)
typedef struct { uint64_t k0; int ok; float y[LANES]; } evalbuf;
static float eval_at(evalbuf *b, uint64_t k) {
  uint64_t k0 = k - k % LANES;
  if (!b->ok || b->k0 != k0) {
    VT x;
    for (int l = 0; l < LANES; l++) x[l] = lanes_f(word_of(v_at(k0 + (uint64_t)l)));
    VT y = LANES_IN_MODE(VT, FNV(x));
    for (int l = 0; l < LANES; l++) b->y[l] = y[l];
    b->k0 = k0;
    b->ok = 1;
  }
  return b->y[k % LANES];
}
#endif
