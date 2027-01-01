/* How near 0 can log(e^x + e^y) come for binary32 x, y?  The axiom `Mathri.TMD.logaddexpf_zero`:

       |log(e^x + e^y)| >= 2^-K |x|   for finite binary32 y <= x < 0,

   K = 57 for x <= -1/2 and K = 52 for x > -1/2.

   For a fixed x, v(y) = log(e^x + e^y) increases with y, and is 0 at y* = log(1 - e^x) alone.

   - x > -log 2: y* < x, and the y that bring v(y) nearest 0 from either side are the two binary32
     numbers around y*. The tool visits every such x (the words 0x80000001 .. 0xbf317217, subnormals
     included) and both numbers, and one more on each side in case y* is rounded across one.
     By the mean value theorem v(y) = (y - y*) e^t/(e^x + e^t) for a t between y* and y, about
     (1 - e^x)(y - y*): with 1 - e^x >= 0.72 |x|, a y with |y - y*| >= 2^-42 has |v| > 2^-43 |x|
     (for |y - y*| < 2^-10, e^t is within 1/1000 of 1 - e^x; farther y have a larger |v|). So y* is
     computed in x87 extended precision first (-expm1l and logl, whose errors, a few units of 2^-63
     relative, move y* by less than 2^-54), and every pair with |y - y*| < 2^-42 is evaluated with
     MPFR at 300 bits.
   - x < -log 2: v(y) <= v(x) = x + log 2 < 0, so |v|/|x| >= 1 - log 2/|x|, least at the binary32
     number next below -log 2: the tool evaluates it.

   Prints the number of x, of pairs evaluated with MPFR, and for each of the two ranges of x the
   least |v|/|x| and its pair: 2^-56.22 at (-0x1.44e756p-1, -0x1.82beccp-1) and
   2^-51.33 at (-0x1.039ccap-8, -0x1.621f0cp+2) (45 s on 4 cores); 2^-28.44 below -log 2.

   cc -O2 -o tmd_logaddexpf_zero tools/tmd/tmd_logaddexpf_zero.c -lmpfr -lgmp -lm -lpthread (x86 only)
   ./tmd_logaddexpf_zero [THREADS]                      45 s on 4 cores */
#include <float.h>
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if LDBL_MANT_DIG != 64
#error "needs the x87 extended format"
#endif

static float f32(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t b32(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

#define LO 0x80000001u
#define HI 0xbf317217u /* the word of the binary32 next above -log 2 */

typedef struct { uint32_t lo; uint64_t n, cnt, close[80]; double best[2]; float bx[2], by[2]; int id, nt; } job_t;

/* log2(|log(e^x + e^y)|/|x|) */
static double dist(float x, float y) {
  mpfr_t a, b;
  mpfr_inits2(300, a, b, (mpfr_ptr)0);
  mpfr_set_flt(a, x, MPFR_RNDN); mpfr_expm1(a, a, MPFR_RNDN);
  mpfr_set_flt(b, y, MPFR_RNDN); mpfr_exp(b, b, MPFR_RNDN);
  mpfr_add(a, a, b, MPFR_RNDN); mpfr_log1p(a, a, MPFR_RNDN);
  mpfr_div_d(a, a, (double)x, MPFR_RNDN); mpfr_abs(a, a, MPFR_RNDN);
  double d;
  if (mpfr_zero_p(a)) d = -1e9;
  else { long e; double m = mpfr_get_d_2exp(&e, a, MPFR_RNDN); d = log2(m) + (double)e; }
  mpfr_clears(a, b, (mpfr_ptr)0);
  return d;
}

static void *run(void *p) {
  job_t *J = p;
  J->best[0] = J->best[1] = 1e9;
  for (uint64_t w = LO + (uint64_t)J->id; w <= HI; w += (uint64_t)J->nt) {
    float x = f32((uint32_t)w);
    J->n++;
    long double ys = logl(-expm1l((long double)x));
    uint32_t w0 = b32((float)ys);
    for (int k = -2; k <= 2; k++) {
      float y = f32(w0 + (uint32_t)k);
      if (!(y <= x) || !(fabsl((long double)y - ys) < 0x1p-42L)) continue;
      J->cnt++;
      double d = dist(x, y);
      int c = d < -79 ? 79 : d > 0 ? 0 : (int)-d;
      J->close[c]++;
      int r = x > -0.5f;
      if (d < J->best[r]) J->best[r] = d, J->bx[r] = x, J->by[r] = y;
    }
  }
  mpfr_free_cache();
  return 0;
}

int main(int argc, char **argv) {
  int nt = argc > 1 ? atoi(argv[1]) : 4;
  if (nt < 1 || nt > 64) return 1;
  pthread_t t[64];
  static job_t J[64];
  for (int i = 0; i < nt; i++) { J[i].id = i; J[i].nt = nt; pthread_create(&t[i], 0, run, &J[i]); }
  uint64_t n = 0, cnt = 0, close[80] = {0};
  double best[2] = {1e9, 1e9}; float bx[2] = {0}, by[2] = {0};
  for (int i = 0; i < nt; i++) {
    pthread_join(t[i], 0);
    n += J[i].n; cnt += J[i].cnt;
    for (int k = 0; k < 80; k++) close[k] += J[i].close[k];
    for (int r = 0; r < 2; r++)
      if (J[i].best[r] < best[r]) best[r] = J[i].best[r], bx[r] = J[i].bx[r], by[r] = J[i].by[r];
  }
  printf("%llu x (words %#x .. %#x), %llu pairs with MPFR\n", (unsigned long long)n, LO, HI, (unsigned long long)cnt);
  for (int k = 0; k < 80; k++) if (close[k]) printf("  |v|/|x| in [2^-%d, 2^-%d): %llu\n", k + 1, k, (unsigned long long)close[k]);
  for (int r = 0; r < 2; r++)
    printf("%s: least |v|/|x| = 2^%.3f at x = %a, y = %a\n", r ? "x > -1/2" : "x <= -1/2", best[r], (double)bx[r], (double)by[r]);
  float b = f32(HI + 1);
  printf("next below -log 2: x = y = %a: 2^%.3f\n", (double)b, dist(b, b));
  return 0;
}
