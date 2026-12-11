/* C side of tests/DiffEval.lean: the same sample through one generated function (FN), the same
 * lines.  Build once per function with -DFN=name; -DMATHRI_TEST_IN for an interval version, whose
 * line ends with lo and hi. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"

#define STR2(x) #x
#define STR(x) STR2(x)

static void line(uint32_t w) {
  float x;
  uint32_t u;
  memcpy(&x, &w, 4);
#ifdef MATHRI_TEST_IN
  mathri_f32_in y = FN(x);
  uint32_t u2;
  memcpy(&u, &y.lo, 4);
  memcpy(&u2, &y.hi, 4);
  printf("%s %08x %08x %08x\n", STR(FN), w, u, u2);
#else
  float y = FN(x);
  memcpy(&u, &y, 4);
  printf("%s %08x %08x\n", STR(FN), w, u);
#endif
}

int main(int argc, char **argv) {
  static const uint32_t fixed[] = {0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000,
    0x00000001, 0x39800000, 0x397FFFFF, 0x43800000, 0x43800001, 0x40490FDB, 0x3FC90FDB, 0x4B400000};
  unsigned long n = argc > 1 ? strtoul(argv[1], NULL, 10) : 1000;
  uint64_t s = 12345;
  for (size_t i = 0; i < sizeof fixed / sizeof fixed[0]; i++) line(fixed[i]);
  for (unsigned long i = 0; i < n; i++) {
    s = (s * 1103515245 + 12345) % 4294967296u;
    uint32_t w = (uint32_t)s;
    s = (s * 1103515245 + 12345) % 4294967296u;
    line(s % 2 == 0 ? w : ((w % 0x43800001u) | (w & 0x80000000u)));
  }
  return 0;
}
