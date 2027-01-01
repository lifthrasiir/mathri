#!/usr/bin/env python3
"""How near the arguments of ellint_3f come to a pole nu sin(phi)^2 = 1 (docs/ellint_3.md).

    tools/tmd/ellint3_poles.py [LO HI]      (words of phi, in hexadecimal; default: all, 1 to 7f7fffff)

For every positive finite binary32 phi, and the three binary32 nu > 1 nearest to 1/sin(phi)^2, it computes
w = 1 - nu sin(phi)^2 and prints the smallest |w| of either sign, for phi below 2^-12, up to pi/2 and beyond.
A nu further away has a larger |w|. The sine is the C library's sinl, which has to be good to 2^-60 (the 80-bit one of x86
is; where long double is double the program stops); a |w| below 2^-46 is computed again by MPFR.
All words take about a minute on 16 threads (Ryzen 7 9700X, WSL). CC and MPFR_PREFIX as in tools/check_c.py."""
import os
import shlex
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[1])); import toolpath  # finds the modules of tools/
from checklib import mpfr_prefix  # noqa: E402

SRC = r'''
#include <float.h>
#include <math.h>
#include <mpfr.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if LDBL_MANT_DIG < 64
#error long double is too short
#endif
#define T 16
typedef struct { double d; float x, n; } R;
static R best[T][3][2];
static uint64_t lo, hi, tested[T];
static float w2f(uint32_t w) { float f; memcpy(&f, &w, 4); return f; }
static void *run(void *a) {
  int id = (int)(intptr_t)a;
  mpfr_t s; mpfr_init2(s, 600);
  for (int z = 0; z < 3; z++) best[id][z][0].d = best[id][z][1].d = 1;
  for (uint64_t w = lo + id; w <= hi; w += T) {
    float x = w2f((uint32_t)w); long double q = sinl(x); q *= q;
    float n0 = (float)(1 / q);
    int z = x < 0x1p-12f ? 0 : x > 1.5707963f ? 2 : 1;
    if (!isfinite(n0)) continue;
    for (int e = -1; e <= 1; e++) {
      float n = e ? nextafterf(n0, e < 0 ? 0 : INFINITY) : n0;
      if (!(n > 1) || !isfinite(n)) continue;
      tested[id]++;
      double v = (double)(1 - n * q);
      if (fabs(v) <= 0x1p-46) {
        mpfr_set_flt(s, x, MPFR_RNDN); mpfr_sin(s, s, MPFR_RNDN); mpfr_sqr(s, s, MPFR_RNDN);
        mpfr_mul_d(s, s, n, MPFR_RNDN); mpfr_ui_sub(s, 1, s, MPFR_RNDN); v = mpfr_get_d(s, MPFR_RNDN);
      }
      R *b = &best[id][z][v < 0];
      if (fabs(v) < b->d) *b = (R){fabs(v), x, n};
    }
  }
  return 0;
}
int main(int argc, char **argv) {
  static const char *const nm[] = {"phi < 2^-12", "2^-12 to pi/2", "phi > pi/2"};
  pthread_t t[T]; uint64_t k = 0;
  (void)argc; lo = strtoul(argv[1], 0, 16); hi = strtoul(argv[2], 0, 16);
  for (int i = 0; i < T; i++) pthread_create(t + i, 0, run, (void *)(intptr_t)i);
  for (int i = 0; i < T; i++) { pthread_join(t[i], 0); k += tested[i]; }
  for (int z = 0; z < 3; z++) for (int s = 0; s < 2; s++) {
    R b = best[0][z][s];
    for (int i = 1; i < T; i++) if (best[i][z][s].d < b.d) b = best[i][z][s];
    if (b.d < 1) printf("%-14s w = %c2^%.2f at phi = %a, nu = %a\n", nm[z], s ? '-' : '+', log2(b.d), b.x, b.n);
  }
  printf("words %08lx to %08lx, %lu pairs\n", (unsigned long)lo, (unsigned long)hi, (unsigned long)k);
}
'''


def main():
    lo, hi = (int(a, 16) for a in sys.argv[1:3]) if len(sys.argv) > 2 else (1, 0x7f7fffff)
    cc = shlex.split(os.environ.get('CC') or 'cc')
    p = mpfr_prefix()
    with tempfile.TemporaryDirectory() as d:
        c, exe = Path(d) / 'p.c', Path(d) / 'p'
        c.write_text(SRC)
        inc = [f'-I{p}/include', f'-L{p}/lib', f'-Wl,-rpath,{p}/lib'] if p else []
        subprocess.run([*cc, '-O2', '-std=gnu99', str(c), '-o', str(exe), *inc, '-lmpfr', '-lgmp', '-lm', '-lpthread'], check=True)
        t = time.time()
        step = 1 << 28
        for a in range(lo, hi + 1, step):  # in parts, for the progress
            subprocess.run([str(exe), f'{a:x}', f'{min(hi, a + step - 1):x}'], check=True)
            print(f'  {time.time() - t:.0f} s', flush=True)


if __name__ == '__main__':
    main()
