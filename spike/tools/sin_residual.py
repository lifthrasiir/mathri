#!/usr/bin/env python3
"""Residual polynomial q(t) = (P(x) - T_N(x)) / x, t = x^2, for an odd sin kernel
P(x) = x + sum_k c_k x^(2k+3) whose coefficients are IEEE words.  Untrusted helper.

Usage: sin_residual.py {f32|f64} N B OUT WORD...
  N   Taylor polynomial through x^(2N+1); B the rational bound on |x| (decimal string).
Prints the numeric error profile on (0, B] and the Taylor remainder B^(2N+2)/(2N+3)!.
"""
import struct, sys
from fractions import Fraction
from math import factorial
import mpmath as mp

mp.mp.prec = 200
fmt, N, B, out, words = sys.argv[1], int(sys.argv[2]), Fraction(sys.argv[3]), sys.argv[4], sys.argv[5:]
dec = (lambda w: struct.unpack('<f', struct.pack('<I', w))[0]) if fmt == 'f32' else \
      (lambda w: struct.unpack('<d', struct.pack('<Q', w))[0])
C = [Fraction(dec(int(w, 16))) for w in words]
pc = [Fraction(1)] + C
q = [(pc[j] if j < len(pc) else 0) - Fraction((-1) ** j, factorial(2 * j + 1)) for j in range(N + 1)]
assert q[0] == 0 and len(pc) <= N + 1
with open(out, 'w') as f:
    for c in q:
        f.write(f"{c.numerator}/{c.denominator}\n" if c.denominator != 1 else f"{c.numerator}\n")
Cm = [mp.mpf(c.numerator) / c.denominator for c in C]
P = lambda x: x * (1 + sum(c * x ** (2 * k + 2) for k, c in enumerate(Cm)))
Bf = mp.mpf(B.numerator) / B.denominator
w = max(abs(P(x) - mp.sin(x)) / x for x in mp.linspace(Bf / 40000, Bf, 40000))
print("max |P-sin|/|x| on (0,B] ~ %s = 2^%.4f" % (mp.nstr(w, 8), float(mp.log(w, 2))))
print("Taylor rem B^(2N+2)/(2N+3)! = %s" % mp.nstr(Bf ** (2 * N + 2) / mp.factorial(2 * N + 3), 5))
