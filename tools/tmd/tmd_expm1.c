/* Audit of the TMD axiom of the correctly rounded binary64 expm1 (Mathri/Expm1/F64/CR/TMD.lean)
   against the hard-to-round cases published by CORE-MATH (src/binary64/expm1/expm1.wc,
   https://gitlab.inria.fr/core-math/core-math): Lefèvre's list on [0, pi] (40 to 58 identical bits
   after the round bit) and BaCSeL's over -0x1.2b708872320e2p+5 <= x <= -2^-52.5 and
   2^-52.5 <= x <= 0x1.62e42fefa39fp+9 (at least 43 identical bits), which finds every input whose
   e^x - 1 lies within 2^-96 ulp of a midpoint or of a binary64.

   For every input x with |x| >= 2^-54, -0x1.2b708872320e2p+5 < x and e^x - 1 < 2^1024 it computes
   e^x - 1 with MPFR at 400 bits and the distance d(x) from it to the nearest midpoint between
   consecutive binary64 numbers, relative to |e^x - 1|. It prints the smallest d(x) and exits with 0
   iff d(x) > 2^-118 for every input.

   Besides the listed inputs it checks the 2^20 inputs on each side of: +-2^-54, +-2^-53 and
   +-2^-52.5 (below 2^-52.5 the searches stop; there x^2/2 crosses half an ulp of x, the only place
   below 2^-52.5 where e^x - 1 can come near a midpoint), the lower end -0x1.2b708872320e2p+5 (one
   ulp above -54*log 2, where e^x - 1 crosses the midpoint -1 + 2^-54) and the upper end
   1024*log 2.

   With `in` first, it audits the strict axiom of `mathri_expm1_in` (Mathri/Expm1/F64/IN/TMD.lean)
   instead, on the same inputs: the distance from e^x - 1 to the nearest binary64 number, relative
   to |e^x - 1|, must be more than 2^-118. Its crossings are those of e^x - 1 with binary64 numbers:
   below 2^-52.5, x^2/2 stays between 1/8 and 1/2 ulp of x, and the list covers the rest; the
   inputs around -53·log 2, where e^x - 1 crosses -1 + 2^-53, are added. Each input is first
   evaluated at 128 bits, and again at 400 bits only when the first evaluation puts it within
   2^-110·|e^x - 1| of a binary64. The 138 inputs the axiom lists apart (expm1InHard, all with
   |x| < 2^-37: x + x^2/2 lies on or next to a binary64 there, which the next terms only just
   leave, down to 2^-150.4·|e^x - 1| at x = +-0x1.7fffffffffffdp-49) are left out of the distance
   and checked to lie strictly between the two adjacent binary64 numbers listed. The inputs are split over threads (THREADS, default 2); progress
   goes to stderr.

     cc -O2 -o tmd_expm1 tools/tmd/tmd_expm1.c -lmpfr -lgmp -lpthread
     ./tmd_expm1 core-math/src/binary64/expm1/expm1.wc     # prints OK and exits with 0
     ./tmd_expm1 in core-math/src/binary64/expm1/expm1.wc  # the strict axiom of expm1_in
*/
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mpfr.h>
#include <pthread.h>
#include <time.h>

enum { BITS = 118 };
static int inmode;
/* expm1InHard (Mathri/Expm1/F64/IN/TMD.lean): the words of x, of RD(e^x - 1) and of RU(e^x - 1) */
static const uint64_t hard[][3] = {
  {0x3ce7fffffffffffdull, 0x3ce8000000000005ull, 0x3ce8000000000006ull},
  {0x3cf7fffffffffffaull, 0x3cf800000000000bull, 0x3cf800000000000cull},
  {0x3d07fffffffffff4ull, 0x3d08000000000017ull, 0x3d08000000000018ull},
  {0x3d17ffffffffffe8ull, 0x3d1800000000002full, 0x3d18000000000030ull},
  {0x3d21ffffffffffe5ull, 0x3d22000000000035ull, 0x3d22000000000036ull},
  {0x3d27ffffffffffd0ull, 0x3d2800000000005full, 0x3d28000000000060ull},
  {0x3d2dffffffffffb5ull, 0x3d2e000000000095ull, 0x3d2e000000000096ull},
  {0x3d31ffffffffffcaull, 0x3d3200000000006bull, 0x3d3200000000006cull},
  {0x3d37ffffffffffa0ull, 0x3d380000000000bfull, 0x3d380000000000c0ull},
  {0x3d3dffffffffff6aull, 0x3d3e00000000012bull, 0x3d3e00000000012cull},
  {0x3d41ffffffffff94ull, 0x3d420000000000d7ull, 0x3d420000000000d8ull},
  {0x3d44ffffffffff6dull, 0x3d45000000000125ull, 0x3d45000000000126ull},
  {0x3d47ffffffffff40ull, 0x3d4800000000017full, 0x3d48000000000180ull},
  {0x3d4affffffffff0dull, 0x3d4b0000000001e5ull, 0x3d4b0000000001e6ull},
  {0x3d4dfffffffffed4ull, 0x3d4e000000000257ull, 0x3d4e000000000258ull},
  {0x3d51ffffffffff28ull, 0x3d520000000001afull, 0x3d520000000001b0ull},
  {0x3d54fffffffffedaull, 0x3d5500000000024bull, 0x3d5500000000024cull},
  {0x3d57fffffffffe80ull, 0x3d580000000002ffull, 0x3d58000000000300ull},
  {0x3d5afffffffffe1aull, 0x3d5b0000000003cbull, 0x3d5b0000000003ccull},
  {0x3d5dfffffffffda8ull, 0x3d5e0000000004afull, 0x3d5e0000000004b0ull},
  {0x3d607ffffffffe95ull, 0x3d608000000002d5ull, 0x3d608000000002d6ull},
  {0x3d61fffffffffe50ull, 0x3d6200000000035full, 0x3d62000000000360ull},
  {0x3d637ffffffffe05ull, 0x3d638000000003f5ull, 0x3d638000000003f6ull},
  {0x3d64fffffffffdb4ull, 0x3d65000000000497ull, 0x3d65000000000498ull},
  {0x3d667ffffffffd5dull, 0x3d66800000000545ull, 0x3d66800000000546ull},
  {0x3d67fffffffffd00ull, 0x3d680000000005ffull, 0x3d68000000000600ull},
  {0x3d697ffffffffc9dull, 0x3d698000000006c5ull, 0x3d698000000006c6ull},
  {0x3d6afffffffffc34ull, 0x3d6b000000000797ull, 0x3d6b000000000798ull},
  {0x3d6c7ffffffffbc5ull, 0x3d6c800000000875ull, 0x3d6c800000000876ull},
  {0x3d6dfffffffffb50ull, 0x3d6e00000000095full, 0x3d6e000000000960ull},
  {0x3d6f7ffffffffad5ull, 0x3d6f800000000a55ull, 0x3d6f800000000a56ull},
  {0x3d707ffffffffd2aull, 0x3d708000000005abull, 0x3d708000000005acull},
  {0x3d71fffffffffca0ull, 0x3d720000000006bfull, 0x3d720000000006c0ull},
  {0x3d737ffffffffc0aull, 0x3d738000000007ebull, 0x3d738000000007ecull},
  {0x3d74fffffffffb68ull, 0x3d7500000000092full, 0x3d75000000000930ull},
  {0x3d767ffffffffabaull, 0x3d76800000000a8bull, 0x3d76800000000a8cull},
  {0x3d77fffffffffa00ull, 0x3d78000000000bffull, 0x3d78000000000c00ull},
  {0x3d797ffffffff93aull, 0x3d79800000000d8bull, 0x3d79800000000d8cull},
  {0x3d7afffffffff868ull, 0x3d7b000000000f2full, 0x3d7b000000000f30ull},
  {0x3d7c7ffffffff78aull, 0x3d7c8000000010ebull, 0x3d7c8000000010ecull},
  {0x3d7dfffffffff6a0ull, 0x3d7e0000000012bfull, 0x3d7e0000000012c0ull},
  {0x3d7f7ffffffff5aaull, 0x3d7f8000000014abull, 0x3d7f8000000014acull},
  {0x3d807ffffffffa54ull, 0x3d80800000000b57ull, 0x3d80800000000b58ull},
  {0x3d813ffffffff9cdull, 0x3d81400000000c65ull, 0x3d81400000000c66ull},
  {0x3d81fffffffff940ull, 0x3d82000000000d7full, 0x3d82000000000d80ull},
  {0x3d82bffffffff8adull, 0x3d82c00000000ea5ull, 0x3d82c00000000ea6ull},
  {0x3d837ffffffff814ull, 0x3d83800000000fd7ull, 0x3d83800000000fd8ull},
  {0x3d843ffffffff775ull, 0x3d84400000001115ull, 0x3d84400000001116ull},
  {0x3d84fffffffff6d0ull, 0x3d8500000000125full, 0x3d85000000001260ull},
  {0x3d85bffffffff625ull, 0x3d85c000000013b5ull, 0x3d85c000000013b6ull},
  {0x3d867ffffffff574ull, 0x3d86800000001517ull, 0x3d86800000001518ull},
  {0x3d873ffffffff4bdull, 0x3d87400000001685ull, 0x3d87400000001686ull},
  {0x3d87fffffffff400ull, 0x3d880000000017ffull, 0x3d88000000001800ull},
  {0x3d88bffffffff33dull, 0x3d88c00000001985ull, 0x3d88c00000001986ull},
  {0x3d897ffffffff274ull, 0x3d89800000001b17ull, 0x3d89800000001b18ull},
  {0x3d8a3ffffffff1a5ull, 0x3d8a400000001cb5ull, 0x3d8a400000001cb6ull},
  {0x3d8afffffffff0d0ull, 0x3d8b000000001e5full, 0x3d8b000000001e60ull},
  {0x3d8bbfffffffeff5ull, 0x3d8bc00000002015ull, 0x3d8bc00000002016ull},
  {0x3d8c7fffffffef14ull, 0x3d8c8000000021d7ull, 0x3d8c8000000021d8ull},
  {0x3d8d3fffffffee2dull, 0x3d8d4000000023a5ull, 0x3d8d4000000023a6ull},
  {0x3d8dffffffffed40ull, 0x3d8e00000000257full, 0x3d8e000000002580ull},
  {0x3d8ebfffffffec4dull, 0x3d8ec00000002765ull, 0x3d8ec00000002766ull},
  {0x3d8f7fffffffeb54ull, 0x3d8f800000002957ull, 0x3d8f800000002958ull},
  {0x3d907ffffffff4a8ull, 0x3d908000000016afull, 0x3d908000000016b0ull},
  {0x3d913ffffffff39aull, 0x3d914000000018cbull, 0x3d914000000018ccull},
  {0x3d91fffffffff280ull, 0x3d92000000001affull, 0x3d92000000001b00ull},
  {0x3d92bffffffff15aull, 0x3d92c00000001d4bull, 0x3d92c00000001d4cull},
  {0x3d937ffffffff028ull, 0x3d93800000001fafull, 0x3d93800000001fb0ull},
  {0x3d943fffffffeeeaull, 0x3d9440000000222bull, 0x3d9440000000222cull},
  {0xbce8000000000003ull, 0xbce7fffffffffffbull, 0xbce7fffffffffffaull},
  {0xbcf8000000000006ull, 0xbcf7fffffffffff5ull, 0xbcf7fffffffffff4ull},
  {0xbd0800000000000cull, 0xbd07ffffffffffe9ull, 0xbd07ffffffffffe8ull},
  {0xbd18000000000018ull, 0xbd17ffffffffffd1ull, 0xbd17ffffffffffd0ull},
  {0xbd2200000000001bull, 0xbd21ffffffffffcbull, 0xbd21ffffffffffcaull},
  {0xbd28000000000030ull, 0xbd27ffffffffffa1ull, 0xbd27ffffffffffa0ull},
  {0xbd2e00000000004bull, 0xbd2dffffffffff6bull, 0xbd2dffffffffff6aull},
  {0xbd32000000000036ull, 0xbd31ffffffffff95ull, 0xbd31ffffffffff94ull},
  {0xbd38000000000060ull, 0xbd37ffffffffff41ull, 0xbd37ffffffffff40ull},
  {0xbd3e000000000096ull, 0xbd3dfffffffffed5ull, 0xbd3dfffffffffed4ull},
  {0xbd4200000000006cull, 0xbd41ffffffffff29ull, 0xbd41ffffffffff28ull},
  {0xbd45000000000093ull, 0xbd44fffffffffedbull, 0xbd44fffffffffedaull},
  {0xbd480000000000c0ull, 0xbd47fffffffffe81ull, 0xbd47fffffffffe80ull},
  {0xbd4b0000000000f3ull, 0xbd4afffffffffe1bull, 0xbd4afffffffffe1aull},
  {0xbd4e00000000012cull, 0xbd4dfffffffffda9ull, 0xbd4dfffffffffda8ull},
  {0xbd520000000000d8ull, 0xbd51fffffffffe51ull, 0xbd51fffffffffe50ull},
  {0xbd55000000000126ull, 0xbd54fffffffffdb5ull, 0xbd54fffffffffdb4ull},
  {0xbd58000000000180ull, 0xbd57fffffffffd01ull, 0xbd57fffffffffd00ull},
  {0xbd5b0000000001e6ull, 0xbd5afffffffffc35ull, 0xbd5afffffffffc34ull},
  {0xbd5e000000000258ull, 0xbd5dfffffffffb51ull, 0xbd5dfffffffffb50ull},
  {0xbd6080000000016bull, 0xbd607ffffffffd2bull, 0xbd607ffffffffd2aull},
  {0xbd620000000001b0ull, 0xbd61fffffffffca1ull, 0xbd61fffffffffca0ull},
  {0xbd638000000001fbull, 0xbd637ffffffffc0bull, 0xbd637ffffffffc0aull},
  {0xbd6500000000024cull, 0xbd64fffffffffb69ull, 0xbd64fffffffffb68ull},
  {0xbd668000000002a3ull, 0xbd667ffffffffabbull, 0xbd667ffffffffabaull},
  {0xbd68000000000300ull, 0xbd67fffffffffa01ull, 0xbd67fffffffffa00ull},
  {0xbd69800000000363ull, 0xbd697ffffffff93bull, 0xbd697ffffffff93aull},
  {0xbd6b0000000003ccull, 0xbd6afffffffff869ull, 0xbd6afffffffff868ull},
  {0xbd6c80000000043bull, 0xbd6c7ffffffff78bull, 0xbd6c7ffffffff78aull},
  {0xbd6e0000000004b0ull, 0xbd6dfffffffff6a1ull, 0xbd6dfffffffff6a0ull},
  {0xbd6f80000000052bull, 0xbd6f7ffffffff5abull, 0xbd6f7ffffffff5aaull},
  {0xbd708000000002d6ull, 0xbd707ffffffffa55ull, 0xbd707ffffffffa54ull},
  {0xbd72000000000360ull, 0xbd71fffffffff941ull, 0xbd71fffffffff940ull},
  {0xbd738000000003f6ull, 0xbd737ffffffff815ull, 0xbd737ffffffff814ull},
  {0xbd75000000000498ull, 0xbd74fffffffff6d1ull, 0xbd74fffffffff6d0ull},
  {0xbd76800000000546ull, 0xbd767ffffffff575ull, 0xbd767ffffffff574ull},
  {0xbd78000000000600ull, 0xbd77fffffffff401ull, 0xbd77fffffffff400ull},
  {0xbd798000000006c6ull, 0xbd797ffffffff275ull, 0xbd797ffffffff274ull},
  {0xbd7b000000000798ull, 0xbd7afffffffff0d1ull, 0xbd7afffffffff0d0ull},
  {0xbd7c800000000876ull, 0xbd7c7fffffffef15ull, 0xbd7c7fffffffef14ull},
  {0xbd7e000000000960ull, 0xbd7dffffffffed41ull, 0xbd7dffffffffed40ull},
  {0xbd7f800000000a56ull, 0xbd7f7fffffffeb55ull, 0xbd7f7fffffffeb54ull},
  {0xbd808000000005acull, 0xbd807ffffffff4a9ull, 0xbd807ffffffff4a8ull},
  {0xbd81400000000633ull, 0xbd813ffffffff39bull, 0xbd813ffffffff39aull},
  {0xbd820000000006c0ull, 0xbd81fffffffff281ull, 0xbd81fffffffff280ull},
  {0xbd82c00000000753ull, 0xbd82bffffffff15bull, 0xbd82bffffffff15aull},
  {0xbd838000000007ecull, 0xbd837ffffffff029ull, 0xbd837ffffffff028ull},
  {0xbd8440000000088bull, 0xbd843fffffffeeebull, 0xbd843fffffffeeeaull},
  {0xbd85000000000930ull, 0xbd84ffffffffeda1ull, 0xbd84ffffffffeda0ull},
  {0xbd85c000000009dbull, 0xbd85bfffffffec4bull, 0xbd85bfffffffec4aull},
  {0xbd86800000000a8cull, 0xbd867fffffffeae9ull, 0xbd867fffffffeae8ull},
  {0xbd87400000000b43ull, 0xbd873fffffffe97bull, 0xbd873fffffffe97aull},
  {0xbd88000000000c00ull, 0xbd87ffffffffe801ull, 0xbd87ffffffffe800ull},
  {0xbd88c00000000cc3ull, 0xbd88bfffffffe67bull, 0xbd88bfffffffe67aull},
  {0xbd89800000000d8cull, 0xbd897fffffffe4e9ull, 0xbd897fffffffe4e8ull},
  {0xbd8a400000000e5bull, 0xbd8a3fffffffe34bull, 0xbd8a3fffffffe34aull},
  {0xbd8b000000000f30ull, 0xbd8affffffffe1a1ull, 0xbd8affffffffe1a0ull},
  {0xbd8bc0000000100bull, 0xbd8bbfffffffdfebull, 0xbd8bbfffffffdfeaull},
  {0xbd8c8000000010ecull, 0xbd8c7fffffffde29ull, 0xbd8c7fffffffde28ull},
  {0xbd8d4000000011d3ull, 0xbd8d3fffffffdc5bull, 0xbd8d3fffffffdc5aull},
  {0xbd8e0000000012c0ull, 0xbd8dffffffffda81ull, 0xbd8dffffffffda80ull},
  {0xbd8ec000000013b3ull, 0xbd8ebfffffffd89bull, 0xbd8ebfffffffd89aull},
  {0xbd8f8000000014acull, 0xbd8f7fffffffd6a9ull, 0xbd8f7fffffffd6a8ull},
  {0xbd90800000000b58ull, 0xbd907fffffffe951ull, 0xbd907fffffffe950ull},
  {0xbd91400000000c66ull, 0xbd913fffffffe735ull, 0xbd913fffffffe734ull},
  {0xbd92000000000d80ull, 0xbd91ffffffffe501ull, 0xbd91ffffffffe500ull},
  {0xbd92c00000000ea6ull, 0xbd92bfffffffe2b5ull, 0xbd92bfffffffe2b4ull},
  {0xbd93800000000fd8ull, 0xbd937fffffffe051ull, 0xbd937fffffffe050ull},
  {0xbd94400000001116ull, 0xbd943fffffffddd5ull, 0xbd943fffffffddd4ull},
};
enum { NHARD = sizeof hard / sizeof hard[0] };

static double *xs;
static long nx, cap;
static long n, bad, nslow;
static double worst, worstx;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static struct timespec t0;
static long ndone, next;

static void add(double x) {
  if (!isfinite(x) || fabs(x) < 0x1p-54 || x <= -0x1.2b708872320e2p+5 || x > 710) return;
  if (inmode) {
    uint64_t w;
    memcpy(&w, &x, 8);
    for (int i = 0; i < NHARD; i++)
      if (w == hard[i][0]) return;
  }
  if (nx == cap) { cap = cap ? 2 * cap : 1 << 20; xs = realloc(xs, cap * sizeof *xs); }
  xs[nx++] = x;
}

/* -log2 of the distance from S = e^x - 1 to the nearest midpoint (cr) or binary64 (in), relative
   to |S|, computed at the precision of S; -1 when e^x - 1 >= 2^1024. */
static double dist(mpfr_t X, mpfr_t S, mpfr_t F, mpfr_t T) {
  mpfr_expm1(S, X, MPFR_RNDN);
  if (mpfr_cmp_ui_2exp(S, 1, 1024) >= 0) return -1;
  long E = mpfr_get_exp(S) - 1;     /* 2^E <= |S| < 2^(E+1) */
  mpfr_abs(F, S, MPFR_RNDN);
  mpfr_mul_2si(F, F, 52 - E, MPFR_RNDN);
  mpfr_frac(F, F, MPFR_RNDN);
  if (inmode) {
    mpfr_ui_sub(T, 1, F, MPFR_RNDN);
    if (mpfr_cmp(T, F) > 0) mpfr_set(T, F, MPFR_RNDN);
  } else {
    mpfr_sub_d(T, F, 0.5, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
  }
  mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
  mpfr_div(T, T, S, MPFR_RNDN);
  mpfr_abs(T, T, MPFR_RNDN);
  return -log2(mpfr_get_d(T, MPFR_RNDN));
}

enum { CH = 4096 };

static void *work(void *arg) {
  (void)arg;
  mpfr_t X, S, F, T, S2, F2, T2;
  mpfr_init2(X, 53);
  mpfr_inits2(128, S, F, T, (mpfr_ptr)0);
  mpfr_inits2(400, S2, F2, T2, (mpfr_ptr)0);
  long myn = 0, mybad = 0, myslow = 0;
  double myworst = 0, myworstx = 0;
  for (;;) {
    long lo = __atomic_fetch_add(&next, CH, __ATOMIC_RELAXED);
    if (lo >= nx) break;
    long hi = lo + CH < nx ? lo + CH : nx;
    for (long i = lo; i < hi; i++) {
      double x = xs[i];
      mpfr_set_d(X, x, MPFR_RNDN);
      double t = dist(X, S, F, T);
      if (t < 0) continue;
      myn++;
      if (t >= 110) { myslow++; t = dist(X, S2, F2, T2); }
      if (t > myworst) { myworst = t; myworstx = x; }
      if (t >= BITS) { mybad++; printf("within 2^-%d: %a (2^-%.3f)\n", BITS, x, t); }
    }
    long d = __atomic_add_fetch(&ndone, hi - lo, __ATOMIC_RELAXED);
    if ((d - (hi - lo)) * 64 / nx != d * 64 / nx) {
      struct timespec t1;
      clock_gettime(CLOCK_MONOTONIC, &t1);
      fprintf(stderr, "done %ld/64  %.0f s\n", d * 64 / nx,
              (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec));
    }
  }
  pthread_mutex_lock(&mu);
  n += myn; bad += mybad; nslow += myslow;
  if (myworst > worst) { worst = myworst; worstx = myworstx; }
  pthread_mutex_unlock(&mu);
  mpfr_clears(X, S, F, T, S2, F2, T2, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}

static void around(double c) {
  double lo = c, hi = c;
  add(c);
  for (int i = 0; i < 1 << 20; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    add(lo); add(hi);
  }
}

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "in")) { inmode = 1; argv++; argc--; }
  if (argc != 2) { fprintf(stderr, "usage: %s [in] expm1.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    add(x);
    if (inmode) add(-x);
  }
  double c[] = {0x1p-54, -0x1p-54, 0x1p-53, -0x1p-53, 0x1.6a09e667f3bccp-53, -0x1.6a09e667f3bccp-53,
                -0x1.2b708872320e2p+5, 0x1.62e42fefa39efp+9, -53 * 0x1.62e42fefa39efp-1};
  for (int i = 0; i < 9; i++) around(c[i]);
  fprintf(stderr, "%ld inputs\n", nx);
  clock_gettime(CLOCK_MONOTONIC, &t0);
  int nt = getenv("THREADS") ? atoi(getenv("THREADS")) : 2;
  pthread_t th[64];
  for (int i = 0; i < nt; i++) pthread_create(&th[i], 0, work, 0);
  for (int i = 0; i < nt; i++) pthread_join(th[i], 0);
  if (inmode) {
    mpfr_t X, S, A, B;
    mpfr_init2(X, 53);
    mpfr_inits2(400, S, A, B, (mpfr_ptr)0);
    for (int i = 0; i < NHARD; i++) {
      double x, d, u;
      memcpy(&x, &hard[i][0], 8); memcpy(&d, &hard[i][1], 8); memcpy(&u, &hard[i][2], 8);
      mpfr_set_d(X, x, MPFR_RNDN);
      mpfr_expm1(S, X, MPFR_RNDN);
      mpfr_set_d(A, d, MPFR_RNDN); mpfr_set_d(B, u, MPFR_RNDN);
      int adj = d > 0 ? hard[i][2] == hard[i][1] + 1 : hard[i][1] == hard[i][2] + 1;
      if (!(adj && mpfr_cmp(A, S) < 0 && mpfr_cmp(S, B) < 0)) {
        bad++;
        printf("listed %a: e^x - 1 not strictly between %a and %a\n", x, d, u);
      }
    }
    printf("listed: %d inputs, each strictly between its two adjacent binary64 numbers\n", NHARD);
  }
  printf("expm1%s: %ld inputs, %ld at 400 bits\n", inmode ? " (in)" : "", n, nslow);
  printf("closest: %a, 2^-%.3f·|e^x - 1|\n", worstx, worst);
  printf("%s: every input is farther than 2^-%d·|e^x - 1|\n", bad ? "FAIL" : "OK", BITS);
  return bad != 0;
}
