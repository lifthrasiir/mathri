/* Three ways to compute the same polynomial, and a function with an unpredictable branch. */
#include <stdint.h>

#define F __builtin_fma

double horner(double x) {
    return F(F(F(F(F(F(F(1./5040, x, 1./720), x, 1./120), x, 1./24), x, 1./6), x, .5), x, 1.), x, 1.);
}

double estrin(double x) {
    double x2 = x * x, x4 = x2 * x2;
    double a = F(x, 1., 1.), b = F(x, 1./6, .5), c = F(x, 1./120, 1./24), d = F(x, 1./5040, 1./720);
    return F(x4, F(x2, d, c), F(x2, b, a));
}

float hornerf(float x) {
    return (float)horner(x);
}

double branchy(double x, double y) {
    if (x < y) return __builtin_sqrt(x) / (y + 1);
    return x * y;
}

uint64_t mix(uint64_t z) {
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9u;
    z = (z ^ z >> 27) * 0x94d049bb133111ebu;
    return z ^ z >> 31;
}
