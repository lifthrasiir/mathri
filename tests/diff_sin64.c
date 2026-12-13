/* C side of tests/DiffEval64.lean: the same sample through one generated binary64 function (FN),
 * the same lines.  Build once per function with -DFN=name; -DMATHRI_TEST_IN for an interval version,
 * whose line ends with lo and hi. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"

#define STR2(x) #x
#define STR(x) STR2(x)

static void line(uint64_t w) {
  double x, y;
  uint64_t u;
  memcpy(&x, &w, 8);
#ifdef MATHRI_TEST_IN
  mathri_f64_in r = FN(x);
  uint64_t u2;
  (void)y;
  memcpy(&u, &r.lo, 8);
  memcpy(&u2, &r.hi, 8);
  printf("%s %016" PRIx64 " %016" PRIx64 " %016" PRIx64 "\n", STR(FN), w, u, u2);
#else
  y = FN(x);
  memcpy(&u, &y, 8);
  printf("%s %016" PRIx64 " %016" PRIx64 "\n", STR(FN), w, u);
#endif
}

int main(int argc, char **argv) {
  static const uint64_t fixed[] = {0x0000000000000000, 0x8000000000000000, 0x7ff0000000000000,
    0xfff0000000000000, 0x7ff8000000000000, 0x0000000000000001, 0x7fefffffffffffff,
    0x3e4fffffffffffff, 0x3e50000000000000, 0x41cfffffffffffff, 0x41d0000000000000,
    0x3ff921fb54442d18, 0x400921fb54442d18, 0x7506ac5b262ca1ff};
  unsigned long n = argc > 1 ? strtoul(argv[1], NULL, 10) : 1000;
  uint64_t s = 12345;
  for (size_t i = 0; i < sizeof fixed / sizeof fixed[0]; i++) line(fixed[i]);
  for (unsigned long i = 0; i < n; i++) {
    s = s * 6364136223846793005u + 1442695040888963407u;
    uint64_t w = s;
    s = s * 6364136223846793005u + 1442695040888963407u;
    uint64_t m = w & 0x800fffffffffffffu, e = (w >> 52) & 0x7ff;
    switch ((s >> 32) % 3) {
    case 0: line(w); break;
    case 1: line(m | (993 + e % 60) << 52); break;
    default: line(m | (1020 + e % 5) << 52); break;
    }
  }
  return 0;
}
