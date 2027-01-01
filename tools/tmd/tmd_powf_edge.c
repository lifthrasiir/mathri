/* The pairs CORE-MATH's search for powf leaves out at the edges of its range.

   1. x^y just below 2^-150.

   src/binary32/pow/worst.c (logged in powf.wc) checks the binary32 pairs (x, y), x > 0, whose
   x^y lies in [2^-150, 2^128]. Below 2^-150 the result rounds to +0, but 2^-150 is itself a
   rounding boundary (the midpoint between +0 and the least subnormal), so a value just below it
   matters as much as one just above. For each binary32 y of the searched ranges, x^y is monotone
   in x, so the value closest to 2^-150 from below comes from one x: the largest x with
   x^y < 2^-150 for y > 0, the least one for y < 0, next to x* = 2^(-150/y). This tool computes
   that value with MPFR for every y and reports the least relative distance 1 - x^y·2^150, and every
   pair closer than 2^-T (T = 90 by default).

   Only y with |y| > 1 can reach 2^-150 with a binary32 x (y > 150/149 for y > 0, |y| > 150/128
   for y < 0); the searched ranges end at 0x1.9fe368p+30 and -0x1.62e43p+30.

   2. y = -0x1.715478p-32. The runs cover [ymin, ymax) (worst.c steps through the words from ymin up
   to ymax excluded, for either sign), so the negative range ends just short of this y, and
   worst.c's own claim for small |y| is strict (x^y rounds to 1 for -0x1.715478p-32 < y < 0). Here
   x^y crosses the midpoint 1 - 2^-25 near the largest binary32: the tool checks every positive
   finite x and reports the least relative distance to a midpoint.

   cc -O2 -o tmd_powf_edge tools/tmd/tmd_powf_edge.c -lmpfr -lgmp -lpthread
   ./tmd_powf_edge [T] [THREADS]

   With `in` first (./tmd_powf_edge in powf.wc [T]) it audits what the strict axiom of the interval
   versions (`mathri_powf_in` and so on) needs instead, in a few seconds. The axiom: for the
   inputs of powf_tmd (the searched y, x^y in [2^-151, 2^128]), either x^y is a binary32 or no
   binary32 lies within 2^-T·x^y (T = 100 by default) of it.
   - The log of CORE-MATH's search (powf.wc) already bounds the distance to the binary32 numbers:
     worst.c lists the (x, y) whose x^y rounded to 24 + m bits (m = 44) is a 25-bit number, i.e.
     the 25-bit numbers, the binary32 numbers (round bit 0) and the midpoints (round bit 1), and
     the 25-bit numbers exactly equal to x^y (a binary32 or a midpoint) are left out. So every
     other x^y is at least 2^-(24+44+1) from every binary32, and the deepest listed has 66
     identical bits. The tool recomputes every listed pair with MPFR and prints the least
     relative distance to a binary32 and to a midpoint, and how many pairs come within 2^-k of
     either (the closest to a binary32: 2^-90.46, at 0x1.fffffp-1, -0x1.fffff6p-3; to a midpoint:
   2^-83.59).
   - Part 1 of the edge, x^y below 2^-150, needs no run: there the nearest binary32 is 0 or the
     least subnormal 2^-149, at least x^y and 2^-150 away, so the distance relative to x^y is at
     least 1/2 (the midpoint 2^-150 is no boundary of the interval).
   - Part 2, y = -0x1.715478p-32, which the search leaves out: x^y = 2^(-|y| log2 x) is in
     [1 - 2^-25, 1 + 2^-24.8] and decreases as x grows, 1 at x = 1, the binary32 numbers around it
     are 1 - 2^-24, 1 and 1 + 2^-23. x^y is farthest from 1 - 2^-24 and 1 + 2^-23, and nearest to 1
     for the x next to 1: the tool checks those two x, the least and the largest positive finite x, and
     reports the least relative distance (2^-55.47, at x = 1 - 2^-24).
   Below the searched y, |y log x| < 2^-25 and x^y lies strictly between the binary32 numbers around
   1, on the side of the sign of y log x; no axiom decides that, and there x^y is as near 1 as
   2^-172 (x = 1 + 2^-23, y = 2^-149), so the strict program must decide the side analytically. */
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int T = 90, NT = 10;
/* the words of y: positive from that of 1 (all y <= 1 are too small) to that of 0x1.9fe368p+30,
   negative the same with the sign bit, up to that of -0x1.62e43p+30 */
static const uint32_t ypos_lo = 0x3f800000u, ypos_hi = 0x4ecff1b4u;
static const uint32_t yneg_lo = 0xbf800000u, yneg_hi = 0xceb17218u;

static float f32(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t b32(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

typedef struct {
  int id;
  uint64_t n, close, n2, close2;
  double best, best2; /* the least log2 of the relative distance, parts 1 and 2 */
  float bx, by, bx2;
} job_t;

static pthread_mutex_t out = PTHREAD_MUTEX_INITIALIZER;

/* x^y·2^150 for the binary32 x: below 1 or not, and -log2(1 - x^y·2^150) when below */
static int below(mpfr_t v, mpfr_t one, float x, float y, double *d) {
  mpfr_t mx, my;
  mpfr_inits2(24, mx, my, (mpfr_ptr)0);
  mpfr_set_flt(mx, x, MPFR_RNDN);
  mpfr_set_flt(my, y, MPFR_RNDN);
  mpfr_pow(v, mx, my, MPFR_RNDN);
  mpfr_mul_2si(v, v, 150, MPFR_RNDN);
  mpfr_clears(mx, my, (mpfr_ptr)0);
  if (mpfr_cmp(v, one) >= 0) return 0;
  mpfr_sub(v, one, v, MPFR_RNDN); /* 1 - x^y·2^150 > 0, rounded at 200 bits */
  long e;
  double m = mpfr_get_d_2exp(&e, v, MPFR_RNDN);
  *d = log2(m) + (double)e; /* log2 of the distance */
  return 1;
}

static void check_y(job_t *J, uint32_t wy, mpfr_t v, mpfr_t one, mpfr_t t) {
  float y = f32(wy);
  /* x* = 2^(-150/y) to 64 bits, then the binary32 neighbours */
  mpfr_set_si(t, -150, MPFR_RNDN);
  mpfr_div_d(t, t, (double)y, MPFR_RNDN);
  mpfr_exp2(t, t, MPFR_RNDN);
  float xs = mpfr_get_flt(t, MPFR_RNDN);
  if (!(xs > 0) || isinf(xs)) return;
  /* the candidates: x* rounded and its two neighbours on either side */
  uint32_t w0 = b32(xs);
  for (int k = -2; k <= 2; k++) {
    uint32_t w = w0 + (uint32_t)k;
    float x = f32(w);
    if (!(x > 0) || isinf(x) || isnan(x)) continue;
    double d;
    if (!below(v, one, x, y, &d)) continue;
    J->n++;
    if (d < J->best) J->best = d, J->bx = x, J->by = y;
    if (d < -T) {
      J->close++;
      pthread_mutex_lock(&out);
      printf("%a,%a # 1 - x^y 2^150 = 2^%.2f\n", (double)x, (double)y, d);
      fflush(stdout);
      pthread_mutex_unlock(&out);
    }
  }
}

static void part2(job_t *J);

static void *run(void *arg) {
  job_t *J = arg;
  mpfr_t v, one, t;
  mpfr_init2(v, 200);
  mpfr_init2(one, 2);
  mpfr_init2(t, 64);
  mpfr_set_ui(one, 1, MPFR_RNDN);
  for (uint32_t w = ypos_lo + (uint32_t)J->id; w <= ypos_hi; w += (uint32_t)NT) check_y(J, w, v, one, t);
  for (uint32_t w = yneg_lo + (uint32_t)J->id; w <= yneg_hi; w += (uint32_t)NT) check_y(J, w, v, one, t);
  part2(J);
  mpfr_clears(v, one, t, (mpfr_ptr)0);
  mpfr_free_cache();
  return 0;
}

/* part 2: the least relative distance from x^y to a binary32 midpoint (all normal here, near 1),
   y = -0x1.715478p-32, over the positive finite x whose words are id mod NT */
static void part2(job_t *J) {
  const float y = -0x1.715478p-32f;
  mpfr_t v, my, mx, r;
  mpfr_init2(v, 200);
  mpfr_init2(r, 200);
  mpfr_inits2(24, mx, my, (mpfr_ptr)0);
  mpfr_set_flt(my, y, MPFR_RNDN);
  for (uint32_t w = 1 + (uint32_t)J->id; w <= 0x7f7fffffu; w += (uint32_t)NT) {
    float x = f32(w);
    mpfr_set_flt(mx, x, MPFR_RNDN);
    mpfr_pow(v, mx, my, MPFR_RNDN);
    /* r = v scaled to [2^23, 2^24), its distance to the nearest half-integer over r */
    long e = mpfr_get_exp(v);
    mpfr_mul_2si(r, v, 24 - e, MPFR_RNDN);
    mpfr_frac(r, r, MPFR_RNDN);
    mpfr_sub_d(r, r, 0.5, MPFR_RNDN);
    mpfr_abs(r, r, MPFR_RNDN);
    long ee;
    double m = mpfr_get_d_2exp(&ee, r, MPFR_RNDN);
    double d = m == 0 ? -1e9 : log2(m) + (double)ee - 24; /* over r < 2^24: at least this */
    J->n2++;
    if (d < J->best2) J->best2 = d, J->bx2 = x;
    if (d < -T) {
      J->close2++;
      pthread_mutex_lock(&out);
      printf("%a,%a # midpoint at 2^%.2f\n", (double)x, (double)y, d);
      fflush(stdout);
      pthread_mutex_unlock(&out);
    }
  }
  mpfr_clears(v, r, mx, my, (mpfr_ptr)0);
}

/* the relative distance of v to the nearest multiple of 2^q (binary32 numbers, the grid of the
   binade) or to the nearest odd multiple of 2^(q-1) (midpoints), as -log2; infinity if it is one */
static double dist32(mpfr_t v, long q, int mid, mpfr_t f, mpfr_t t) {
  mpfr_mul_2si(f, v, -q, MPFR_RNDN);
  if (mid) mpfr_sub_d(f, f, 0.5, MPFR_RNDN);
  mpfr_rint(t, f, MPFR_RNDN);
  mpfr_sub(t, f, t, MPFR_RNDN);
  mpfr_abs(t, t, MPFR_RNDN);
  if (mpfr_zero_p(t)) return INFINITY;
  mpfr_mul_2si(t, t, q, MPFR_RNDN);
  mpfr_div(t, t, v, MPFR_RNDN);
  long e;
  double m = mpfr_get_d_2exp(&e, t, MPFR_RNDN);
  return -(log2(m) + (double)e);
}

/* x^y for the binary32 x, y, at 200 bits: the closest distances; false if outside the axiom's
   range [2^-151, 2^128] */
static int in_pair(float x, float y, mpfr_t v, mpfr_t f, mpfr_t t, double *tb, double *tm, int *exact) {
  mpfr_t mx, my;
  mpfr_inits2(24, mx, my, (mpfr_ptr)0);
  mpfr_set_flt(mx, x, MPFR_RNDN);
  mpfr_set_flt(my, y, MPFR_RNDN);
  int inexact = mpfr_pow(v, mx, my, MPFR_RNDN);
  mpfr_clears(mx, my, (mpfr_ptr)0);
  long e = mpfr_get_exp(v) - 1;
  if (e < -151 || e > 128) return 0;
  long q = e >= -126 ? e - 23 : -149; /* the ulp of the binary32 grid */
  *tb = dist32(v, q, 0, f, t);
  *tm = dist32(v, q, 1, f, t);
  *exact = !inexact && isinf(*tb);
  return 1;
}

static int in_main(const char *path) {
  FILE *in = fopen(path, "r");
  if (!in) { perror(path); return 2; }
  mpfr_t v, f, t;
  mpfr_inits2(200, v, f, t, (mpfr_ptr)0);
  char line[512];
  long n = 0, nex = 0, cnt[2][8] = {{0}};
  double best[2] = {0, 0}, bx[2] = {0, 0}, by[2] = {0, 0};
  int deepest = 0;
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (!h) continue; /* the pairs with a count k: the search's findings */
    int k = atoi(h + 1);
    *h = 0;
    char *c = strchr(line, ',');
    if (!c) continue;
    *c = 0;
    float x = strtof(line, 0), y = strtof(c + 1, 0);
    double tb, tm;
    int exact;
    if (!(x > 0) || !in_pair(x, y, v, f, t, &tb, &tm, &exact)) continue;
    n++;
    if (k > deepest) deepest = k;
    if (exact) { nex++; continue; }
    double d[2] = {tb, tm};
    for (int m = 0; m < 2; m++) {
      for (int j = 0; j < 8; j++) if (d[m] >= 60 + 6 * j) cnt[m][j]++;
      if (d[m] > best[m]) best[m] = d[m], bx[m] = x, by[m] = y;
    }
  }
  fclose(in);
  printf("powf.wc: %ld listed pairs with a count in the range (deepest %d), %ld of them exactly a "
         "binary32\n", n, deepest, nex);
  for (int j = 0; j < 8; j++)
    printf("  within 2^-%d·x^y: %ld of a binary32, %ld of a midpoint\n", 60 + 6 * j, cnt[0][j], cnt[1][j]);
  printf("closest to a binary32: 2^-%.3f at %a,%a; to a midpoint: 2^-%.3f at %a,%a\n", best[0],
         bx[0], by[0], best[1], bx[1], by[1]);
  /* part 2 */
  const float y2 = -0x1.715478p-32f;
  float xs[4] = {nextafterf(1, 0), nextafterf(1, 2), 0x1p-149f, 0x1.fffffep+127f};
  double w2 = 0, wx = 0;
  for (int i = 0; i < 4; i++) {
    double tb, tm;
    int exact;
    if (!in_pair(xs[i], y2, v, f, t, &tb, &tm, &exact)) continue;
    printf("y = -0x1.715478p-32, x = %a: 2^-%.3f of a binary32\n", (double)xs[i], tb);
    if (tb > w2) w2 = tb, wx = xs[i];
  }
  int ok = best[0] < T && w2 < T;
  printf("%s: no x^y within 2^-%d of a binary32 (listed pairs: closest 2^-%.2f; y = -0x1.715478p-32: "
         "closest 2^-%.2f at x = %a)\n", ok ? "OK" : "FAIL", T, best[0], w2, wx);
  return !ok;
}

int main(int argc, char **argv) {
  if (argc > 1 && !strcmp(argv[1], "in")) {
    if (argc < 3) { fprintf(stderr, "usage: %s in powf.wc [T]\n", argv[0]); return 2; }
    if (argc > 3) T = atoi(argv[3]); else T = 100;
    return in_main(argv[2]);
  }
  if (argc > 1) T = atoi(argv[1]);
  if (argc > 2) NT = atoi(argv[2]);
  pthread_t th[64];
  job_t J[64];
  for (int i = 0; i < NT; i++) {
    memset(&J[i], 0, sizeof J[i]);
    J[i].id = i;
    J[i].best = J[i].best2 = 1e9;
    pthread_create(&th[i], 0, run, &J[i]);
  }
  uint64_t n = 0, close = 0, n2 = 0, close2 = 0;
  double best = 1e9, best2 = 1e9;
  float bx = 0, by = 0, bx2 = 0;
  for (int i = 0; i < NT; i++) {
    pthread_join(th[i], 0);
    n += J[i].n;
    close += J[i].close;
    if (J[i].best < best) best = J[i].best, bx = J[i].bx, by = J[i].by;
    n2 += J[i].n2;
    close2 += J[i].close2;
    if (J[i].best2 < best2) best2 = J[i].best2, bx2 = J[i].bx2;
  }
  printf("# y in [1, 0x1.9fe368p+30] and [-0x1.62e43p+30, -1], T = 2^-%d: %llu pair(s) below "
         "2^-150 checked, %llu closer than 2^-T, closest 2^%.2f at %a,%a\n",
         T, (unsigned long long)n, (unsigned long long)close, best, (double)bx, (double)by);
  printf("# y = -0x1.715478p-32, every positive finite x, T = 2^-%d: %llu pair(s), %llu closer than "
         "2^-T to a midpoint, closest 2^%.2f at x = %a\n",
         T, (unsigned long long)n2, (unsigned long long)close2, best2, (double)bx2);
  return close != 0 || close2 != 0;
}
