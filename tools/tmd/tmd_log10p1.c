/* Audit of the TMD axiom of the correctly rounded binary64 log10p1 (Mathri/Log10p1/F64/CR/TMD.lean)
   against the hard-to-round cases published by CORE-MATH
   (src/binary64/log10p1/log10p1.wc, https://gitlab.inria.fr/core-math/core-math).

   log10p1(x0·2^e) is no function of log10p1(x0) and e, so every listed input is checked as it is,
   and its two neighbours. For each x it computes y = log10p1(x) with MPFR at 400 bits and two
   distances relative to |y|: dm, to the nearest rounding boundary of round-to-nearest (a midpoint
   between consecutive binary64 numbers, subnormals included), and db, to the nearest binary64.
   The exact cases x = 10^k - 1 (k = 1 … 15) are skipped.

   Besides the list it checks the 2^17 inputs on each side of 0, -1/2, ±2^-1022 and of the branch
   points 2^-T (T = TINY below), and the 2^13 on each side of every 10^k - 1 for k in [1, 22].

   It prints, per region of |x|, the closest input for dm and db, a histogram of -log2 dm, and every
   input with dm or db below 2^-BITS. Progress goes to stderr.

   Then it checks what the axiom `Mathri.TMD.log10p1_tmd` states, on these inputs: dm > 2^-AXB for
   every input but log10p1HardX (so that y ± 2^-AXB·|y| round the same way), and RN(log10p1(HardX))
   is log10p1HardY. It prints OK and exits with 0 when both hold, FAIL and 1 otherwise.

   With `in` first, it checks the axiom `Mathri.TMD.log10p1_in_tmd` of `mathri_log10p1_in` instead
   (Mathri/Log10p1/F64/IN/TMD.lean), on every listed input with both signs and its two neighbours,
   and the same inputs around the branch points: db > 2^-INB for every input but log10p1InHardX
   (the exact cases and 0 are skipped), and log10p1InHardLo < log10p1(log10p1InHardX) <
   log10p1InHardHi. Below 2^-125 it checks every input, by continued fractions: there
   |log10p1(x)| is n·b/2^1074 (b = 1/ln 10, n < 3·2^52, x = ±n·2^-1074 subnormal or below
   3·2^-1022) or M·b·2^e (b = 2/ln 10 or 4/ln 10, M < 2^53 the significand of x, the grid of the
   result at 2^e) within a relative 2^-125, and for n < q(k+1) (q(k) the denominators of the
   convergents of b) the distance of n·b to the integers is at least that of q(k)·b.

     cc -O2 -o tmd_log10p1 tools/tmd/tmd_log10p1.c -lmpfr -lgmp
     ./tmd_log10p1 core-math/src/binary64/log10p1/log10p1.wc
     ./tmd_log10p1 in core-math/src/binary64/log10p1/log10p1.wc
*/
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <mpfr.h>

enum { BITS = 112, NREG = 6, AXB = 118, INB = 119 };

/* The words of the axiom's exception and of its rounding (Mathri/Log10p1/F64/CR/TMD.lean). */
static const unsigned long long HARDX = 0x5ace12d66744ff81ull, HARDY = 0x40602d4f53729e45ull;
/* The words of the exception of the strict axiom and the binary64 numbers around its log10p1
   (Mathri/Log10p1/F64/IN/TMD.lean). */
static const unsigned long long INHARDX = 0x403be41d8fa665faull, INHARDLO = 0x3ff75f49c6ad3badull,
  INHARDHI = 0x3ff75f49c6ad3baeull;
static long nbad;
static int inmode;

static mpfr_t X, Y, F, T, U;
static long n, hist[200];
static double worstm[NREG], worstmx[NREG], worstb[NREG], worstbx[NREG];
static const char *regname[NREG] = {"|x| < 2^-60", "2^-60 <= |x| < 2^-26", "2^-26 <= x < 2^53",
  "-1 < x <= -2^-26", "x >= 2^53", "unused"};

static int exact(double x) {
  double p = 10;
  for (int k = 1; k <= 15; k++, p *= 10) if (x == p - 1) return 1;
  return 0;
}

static int region(double x) {
  double a = fabs(x);
  if (a < 0x1p-60) return 0;
  if (a < 0x1p-26) return 1;
  if (x < 0) return 3;
  if (x < 0x1p53) return 2;
  return 4;
}

static double dist(int in_mode) {
  /* F = frac(|y|/ulp) already set */
  if (in_mode) { mpfr_ui_sub(T, 1, F, MPFR_RNDN); mpfr_min(T, T, F, MPFR_RNDN); }
  else { mpfr_sub_d(T, F, 0.5, MPFR_RNDN); mpfr_abs(T, T, MPFR_RNDN); }
  return 0;
}

static void check(double x) {
  if (!(x > -1) || !isfinite(x) || x == 0) return;
  if (exact(x)) return;
  n++;
  mpfr_set_d(X, x, MPFR_RNDN);
  mpfr_log10p1(Y, X, MPFR_RNDN);
  long E = mpfr_get_exp(Y) - 1;
  if (E < -1022) E = -1022;
  mpfr_abs(U, Y, MPFR_RNDN);
  mpfr_mul_2si(U, U, 52 - E, MPFR_RNDN);
  mpfr_frac(F, U, MPFR_RNDN);
  double t[2];
  for (int m = 0; m < 2; m++) {
    dist(m);
    mpfr_mul_2si(T, T, E - 52, MPFR_RNDN);
    mpfr_div(T, T, Y, MPFR_RNDN);
    mpfr_abs(T, T, MPFR_RNDN);
    t[m] = 999;
    if (!mpfr_zero_p(T)) { mpfr_log2(T, T, MPFR_RNDN); t[m] = -mpfr_get_d(T, MPFR_RNDN); }
  }
  int r = region(x);
  if (t[0] > worstm[r]) { worstm[r] = t[0]; worstmx[r] = x; }
  if (t[1] > worstb[r]) { worstb[r] = t[1]; worstbx[r] = x; }
  int b = t[0] < 199 ? (int)t[0] : 199;
  hist[b]++;
  unsigned long long w;
  memcpy(&w, &x, 8);
  if (!inmode && t[0] >= AXB && w != HARDX) {
    nbad++;
    printf("AXIOM VIOLATED %a  0x%016llx  mid 2^-%.3f\n", x, w, t[0]);
  }
  if (inmode && t[1] >= INB && w != INHARDX) {
    nbad++;
    printf("AXIOM VIOLATED %a  0x%016llx  b64 2^-%.3f\n", x, w, t[1]);
  }
  if (t[0] >= BITS || t[1] >= BITS)
    printf("hard %a  0x%016llx  mid 2^-%.3f  b64 2^-%.3f\n", x,
           (unsigned long long)*(unsigned long long *)&x, t[0], t[1]);
}

static void around(double c, int k) {
  double lo = c, hi = c;
  check(c);
  for (int i = 0; i < k; i++) {
    lo = nextafter(lo, -INFINITY); hi = nextafter(hi, INFINITY);
    check(lo); check(hi);
  }
}

/* The continued fraction of b = c/ln 10: for every n in [1, N), the distance of n·b to the
   integers exceeds n·b·2^-INB·(1 + 2^-100) + 2^-D. Returns the smallest margin in bits. */
static double cf_check(int c, double N, int D, int *ok) {
  mpfr_t b, r, q0, q1, p0, p1, t, u, d;
  mpfr_inits2(400, b, r, q0, q1, p0, p1, t, u, d, (mpfr_ptr)0);
  mpfr_const_log2(t, MPFR_RNDN);              /* b = c/ln 10, ln 10 = log 10 */
  mpfr_set_ui(t, 10, MPFR_RNDN);
  mpfr_log(t, t, MPFR_RNDN);
  mpfr_ui_div(b, c, t, MPFR_RNDN);
  mpfr_set(r, b, MPFR_RNDN);
  /* convergents p/q: p(-1) = 1, q(-1) = 0; p(0) = a0, q(0) = 1 */
  mpfr_floor(t, r);
  mpfr_set_ui(p0, 1, MPFR_RNDN); mpfr_set_ui(q0, 0, MPFR_RNDN);
  mpfr_set(p1, t, MPFR_RNDN); mpfr_set_ui(q1, 1, MPFR_RNDN);
  mpfr_sub(r, r, t, MPFR_RNDN);
  double worst = 1e9;
  for (int k = 0; mpfr_cmp_d(q1, N) < 0 && k < 200; k++) {
    /* next partial quotient */
    mpfr_ui_div(r, 1, r, MPFR_RNDN);
    mpfr_floor(t, r);
    mpfr_sub(r, r, t, MPFR_RNDN);
    mpfr_fma(u, t, q1, q0, MPFR_RNDN);         /* q(k+1) */
    mpfr_fma(d, t, p1, p0, MPFR_RNDN);         /* p(k+1) */
    /* ||q(k) b|| = |q(k) b - p(k)| */
    mpfr_mul(t, q1, b, MPFR_RNDN);
    mpfr_sub(t, t, p1, MPFR_RNDN);
    mpfr_abs(t, t, MPFR_RNDN);
    /* the bound for n < min(q(k+1), N) */
    double nmax = mpfr_cmp_d(u, N) < 0 ? mpfr_get_d(u, MPFR_RNDU) - 1 : N - 1;
    mpfr_set_d(p0, nmax, MPFR_RNDU);
    mpfr_mul(p0, p0, b, MPFR_RNDU);
    mpfr_mul_2si(p0, p0, -INB, MPFR_RNDU);
    mpfr_set_ui(q0, 1, MPFR_RNDN);
    mpfr_mul_2si(q0, q0, -100, MPFR_RNDN);
    mpfr_add_ui(q0, q0, 1, MPFR_RNDU);
    mpfr_mul(p0, p0, q0, MPFR_RNDU);
    mpfr_set_ui(q0, 1, MPFR_RNDN);
    mpfr_mul_2si(q0, q0, -D, MPFR_RNDN);
    mpfr_add(p0, p0, q0, MPFR_RNDU);           /* the threshold */
    if (mpfr_cmp(t, p0) <= 0) *ok = 0;
    mpfr_div(p0, t, p0, MPFR_RNDN);
    mpfr_log2(p0, p0, MPFR_RNDN);
    double m = mpfr_get_d(p0, MPFR_RNDN);
    if (m < worst) worst = m;
    /* shift */
    mpfr_set(q0, q1, MPFR_RNDN); mpfr_set(q1, u, MPFR_RNDN);
    mpfr_set(p0, p1, MPFR_RNDN); mpfr_set(p1, d, MPFR_RNDN);
  }
  mpfr_clears(b, r, q0, q1, p0, p1, t, u, d, (mpfr_ptr)0);
  return worst;
}

static int finish_in(void) {
  int ok = 1;
  /* below 2^-125: subnormal grid (n < 3·2^52, b = 1/ln 10, the other terms below 2^-900) and
     normal results (M < 2^53, b = 2/ln 10 or 4/ln 10, the other terms below 2^-71) */
  double m1 = cf_check(1, 0x3p52, 900, &ok);
  double m2 = cf_check(2, 0x1p53, 71, &ok);
  double m4 = cf_check(4, 0x1p53, 71, &ok);
  printf("below 2^-125: margins over 2^-%d: %.2f, %.2f, %.2f bits (1/ln 10, 2/ln 10, 4/ln 10): %s\n",
         INB, m1, m2, m4, ok ? "ok" : "FAIL");
  /* the exception lies strictly between INHARDLO and INHARDHI */
  double hx, lo, hi;
  unsigned long long w = INHARDX;
  memcpy(&hx, &w, 8);
  w = INHARDLO; memcpy(&lo, &w, 8);
  w = INHARDHI; memcpy(&hi, &w, 8);
  mpfr_set_d(X, hx, MPFR_RNDN);
  mpfr_log10p1(Y, X, MPFR_RNDN);
  int hok = mpfr_cmp_d(Y, lo) > 0 && mpfr_cmp_d(Y, hi) < 0;
  printf("%a < log10p1(%a) < %a: %s\n", lo, hx, hi, hok ? "yes" : "NO");
  if (nbad == 0 && hok && ok) { printf("OK\n"); return 0; }
  printf("FAIL: %ld inputs within 2^-%d of a binary64\n", nbad, INB);
  return 1;
}

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "in")) { inmode = 1; argv++; argc--; }
  if (argc != 2) { fprintf(stderr, "usage: %s [in] log10p1.wc\n", argv[0]); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  setvbuf(stdout, 0, _IOLBF, 0);
  mpfr_init2(X, 53);
  mpfr_inits2(400, Y, F, T, U, (mpfr_ptr)0);
  time_t t0 = time(0), tl = t0;
  long lines = 0;
  char line[512];
  while (fgets(line, sizeof line, in)) {
    char *h = strchr(line, '#');
    if (h) *h = 0;
    char *end;
    double x = strtod(line, &end);
    if (end == line) continue;
    around(x, 1);
    if (inmode) around(-x, 1);
    if (++lines % 4096 == 0 && time(0) - tl >= 30) {
      tl = time(0);
      fprintf(stderr, "list: %ld lines  %ld s\n", lines, (long)(tl - t0));
    }
  }
  fprintf(stderr, "list done: %ld lines  %ld s\n", lines, (long)(time(0) - t0));
  int K = getenv("TMD_NOEXTRA") ? 0 : 1 << 17;
  around(0.0, K); around(-0.5, K);
  around(0x1p-1022, K); around(-0x1p-1022, K);
  double br[] = {0x1p-60, 0x1p-26, 0x1p-30, 0x1p-53, 0x1p53, 1.0};
  for (int i = 0; i < 6; i++) { around(br[i], K); around(-br[i], K); }
  double p = 10;
  for (int k = 1; k <= 22; k++, p *= 10) around(p - 1, K >> 4);
  fprintf(stderr, "all done  %ld s\n", (long)(time(0) - t0));
  printf("log10p1: %ld inputs\n", n);
  for (int b = 100; b < 200; b++) if (hist[b]) printf("  mid 2^-%d..: %ld\n", b, hist[b]);
  for (int r = 0; r < NREG - 1; r++)
    printf("%-22s closest mid %a (2^-%.3f), closest b64 %a (2^-%.3f)\n", regname[r],
           worstmx[r], worstm[r], worstbx[r], worstb[r]);
  if (inmode) return finish_in();
  /* the exception rounds to HARDY */
  double hx, hy;
  unsigned long long hxw = HARDX;
  memcpy(&hx, &hxw, 8);
  mpfr_set_d(X, hx, MPFR_RNDN);
  mpfr_t R;
  mpfr_init2(R, 53);
  mpfr_log10p1(Y, X, MPFR_RNDN);
  mpfr_set(R, Y, MPFR_RNDN);
  hy = mpfr_get_d(R, MPFR_RNDN);
  unsigned long long hyw;
  memcpy(&hyw, &hy, 8);
  int hok = hyw == HARDY;
  printf("RN(log10p1(%a)) = %a: %s\n", hx, hy, hok ? "log10p1HardY" : "NOT log10p1HardY");
  mpfr_clear(R);
  if (nbad == 0 && hok) { printf("OK\n"); return 0; }
  printf("FAIL: %ld inputs within 2^-%d of a midpoint\n", nbad, AXB);
  return 1;
}
