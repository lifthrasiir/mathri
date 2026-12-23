/* The indexes an exhaustive harness walks: all of [0, nv), or a sample of them.
 *
 * SAMPLE32_FOR(k, lo, hi) runs its body on the indexes lo <= k < hi, in increasing order: every one,
 * or after sample32_init, with the environment variable MATHRI_TEST_SAMPLE=N, those of the sample:
 *
 * - one index at random in each of N equal parts of [0, nv), the same ones in every run;
 * - the words of the file MATHRI_TEST_WORDS (as for tests/vec_sinf.c: a 32-bit integer or a float
 *   literal each, the constants of the function's C), plus and minus 1, and the special words, each
 *   of either sign.
 *
 * index_of(w) is the index of the word w, or -1 if the harness has none (a bounded domain).
 */
#ifndef MATHRI_TEST_SAMPLE32_H
#define MATHRI_TEST_SAMPLE32_H

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t *sample32_ks; /* NULL: every index */
static uint64_t sample32_n;

/* The position of the first index from lo on, and the index at a position. */
static inline uint64_t sample32_at(uint64_t lo) {
  if (!sample32_ks) return lo;
  uint64_t a = 0, b = sample32_n;
  while (a < b) {
    uint64_t m = (a + b) / 2;
    if (sample32_ks[m] < lo) a = m + 1; else b = m;
  }
  return a;
}
static inline uint64_t sample32_k(uint64_t i) {
  return !sample32_ks ? i : i < sample32_n ? sample32_ks[i] : UINT64_MAX;
}
#define SAMPLE32_FOR(k, lo, hi) \
  for (uint64_t k##_i = sample32_at(lo), k; (k = sample32_k(k##_i)) < (hi); k##_i++)

static int sample32_cmp(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return (x > y) - (x < y);
}

/* The word of an index that is a word itself. */
static inline int64_t sample32_word(uint32_t w) { return w; }

static inline void sample32_init(uint64_t nv, int64_t (*index_of)(uint32_t)) {
  const char *s = getenv("MATHRI_TEST_SAMPLE"), *path = getenv("MATHRI_TEST_WORDS");
  if (!s || !*s) return;
  uint64_t n = strtoull(s, NULL, 10);
  if (n == 0 || n > nv) { fprintf(stderr, "MATHRI_TEST_SAMPLE=%s: not in 1 .. %" PRIu64 "\n", s, nv); exit(2); }
  static const uint32_t special[] = {0, 1, 0x007fffff, 0x00800000, 0x3f800000, 0x7f7fffff,
                                     0x7f800000, 0x7f800001, 0x7fc00000, 0x7fffffff};
  size_t nw = sizeof special / sizeof special[0], cap = nw + 1024;
  uint32_t *ws = malloc(cap * sizeof *ws);
  if (!ws) { fprintf(stderr, "sample32: out of memory\n"); exit(2); }
  memcpy(ws, special, sizeof special);
  if (path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(2); }
    char tok[128];
    while (fscanf(f, "%127s", tok) == 1) {
      if (nw == cap && !(ws = realloc(ws, (cap *= 2) * sizeof *ws))) {
        fprintf(stderr, "sample32: out of memory\n");
        exit(2);
      }
      if (strchr(tok, 'p')) {
        float x = strtof(tok, NULL);
        memcpy(&ws[nw++], &x, 4);
      } else {
        ws[nw++] = (uint32_t)strtoul(tok, NULL, 0);
      }
    }
    fclose(f);
  }
  uint64_t *ks = malloc((n + 6 * nw) * sizeof *ks), m = 0;
  if (!ks) { fprintf(stderr, "sample32: out of memory\n"); exit(2); }
  uint64_t state = 0x9e3779b97f4a7c15u;
  for (uint64_t i = 0; i < n; i++) {
    uint64_t lo = (uint64_t)((double)nv / (double)n * (double)i);
    uint64_t hi = (uint64_t)((double)nv / (double)n * (double)(i + 1));
    /* splitmix64 */
    uint64_t z = (state += 0x9e3779b97f4a7c15u);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
    z ^= z >> 31;
    ks[m++] = lo + (hi > lo ? z % (hi - lo) : 0);
  }
  for (size_t i = 0; i < nw; i++)
    for (int d = -1; d <= 1; d++)
      for (int sg = 0; sg < 2; sg++) {
        int64_t k = index_of((ws[i] + (uint32_t)d) ^ ((uint32_t)sg << 31));
        if (k >= 0 && (uint64_t)k < nv) ks[m++] = (uint64_t)k;
      }
  free(ws);
  qsort(ks, m, sizeof *ks, sample32_cmp);
  uint64_t u = 0;
  for (uint64_t i = 0; i < m; i++)
    if (u == 0 || ks[u - 1] != ks[i]) ks[u++] = ks[i];
  sample32_ks = ks;
  sample32_n = u;
}

#endif
