/* C side of tests/DiffEval2.lean: the same pairs through one generated function of two binary32
 * arguments (FN), the same lines. Build once per function with -DFN=name. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "mathri.h"

#define STR2(x) #x
#define STR(x) STR2(x)

static void line(uint32_t w, uint32_t v) {
  float x, y, z;
  uint32_t u;
  memcpy(&x, &w, 4);
  memcpy(&y, &v, 4);
  z = FN(x, y);
  memcpy(&u, &z, 4);
  printf("%s %08x %08x %08x\n", STR(FN), w, v, u);
}

int main(int argc, char **argv) {
  static const uint32_t fixed[] = {0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000,
    0x00000001, 0x007FFFFF, 0x3F800000, 0x7F7FFFFF};
  enum { NF = sizeof fixed / sizeof fixed[0] };
  unsigned long n = argc > 1 ? strtoul(argv[1], NULL, 10) : 1000;
  uint64_t s = 12345;
  for (int i = 0; i < NF; i++)
    for (int j = 0; j < NF; j++) line(fixed[i], fixed[j]);
  for (unsigned long i = 0; i < n; i++) {
    s = (s * 1103515245 + 12345) % 4294967296u;
    uint32_t w = (uint32_t)s;
    s = (s * 1103515245 + 12345) % 4294967296u;
    uint32_t v = (uint32_t)s;
    s = (s * 1103515245 + 12345) % 4294967296u;
    /* half of the pairs with the same exponent */
    line(w, s % 2 == 0 ? v : ((w & 0x7F800000u) | (v & 0x807FFFFFu)));
  }
  return 0;
}
