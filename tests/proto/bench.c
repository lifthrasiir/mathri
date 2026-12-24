/* Times the prototypes of tests/proto beside the present programs and CORE-MATH, with the inputs and
   the method of tests/bench_table.c, which this file includes.

     clang -O3 -march=x86-64-v3 -std=gnu11 -ffp-contract=off -fno-math-errno -Ic tests/proto/bench.c \
       pow.o powf.o cr_pow.o cr_powf.o libmathri.a -lm

   The columns are bench_table's: ns latency, ns throughput, cycles latency, cycles throughput (-
   without a PMU). The last line is the clock, measured by a chain of dependent adds. */
#define main bench_table_main
#include "../bench_table.c"
#undef main
double proto_pow(double, double), proto_pow_now(double, double), cr_pow(double, double);
float proto_powf(float, float), cr_powf(float, float);
static double ghz(void) {
  double best = 0;
  for (int k = 0; k < 20; k++) {
    unsigned long long x = 0, one = 1; const double t0 = now();
    for (int i = 0; i < 1 << 18; i++) __asm__ volatile("add %1,%0\n\tadd %1,%0\n\tadd %1,%0\n\tadd %1,%0" : "+r"(x) : "r"(one));
    const double h = 4.0 * (1 << 18) / (now() - t0) * 1e-9; if (h > best) best = h;
  }
  return best;
}
int main(int argc, char **argv) {
  if (argc > 1) filt = argv[1];
  cyc_init();
  srand(3);
  for (int i = 0; i < NA; i++) {
    fi[i] = 0x1.921fb6p0f * ((rand() + 1.0f) / ((float)RAND_MAX + 1.0f));
    di[i] = 0x1.921fb54442d18p0 * ((rand() + 1.0) / ((double)RAND_MAX + 1.0));
    fj[i] = 4.0f * (2.0f * rand() / (float)RAND_MAX - 1.0f);
    dj[i] = 4.0 * (2.0 * rand() / (double)RAND_MAX - 1.0);
  }
  S64N2(cr_pow, "cr_pow"); S64N2(mathri_impl_pow_cr, "pow_cr"); S64N2(mathri_impl_pow_p0, "pow_p0");
  S64N2(proto_pow_now, "proto_pow_now"); S64N2(proto_pow, "proto_pow"); S64N2(pow, "glibc_pow");
#ifndef PROTO_NO_POWF
  S32N2(cr_powf, "cr_powf"); S32N2(mathri_impl_powf_cr, "powf_cr"); S32N2(mathri_impl_powf_p0, "powf_p0");
  S32N2(proto_powf, "proto_powf"); S32N2(powf, "glibc_powf");
#endif
  printf("clock %.3f GHz\n", ghz());
  return 0;
}
