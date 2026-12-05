#!/usr/bin/env python3
"""Relative-error minimax for sin on [-B, B] with P(x) = x + x^3 Q(x^2), deg Q = m-1.

Usage: remez_sin_odd.py B m {f32|f64}.  Prints the real minimax coefficients, the coefficients
rounded to the target format (round-to-nearest, no fpminimax refinement), their bit patterns and
the relative error of the rounded polynomial.  Untrusted helper.
"""
import struct, sys
import mpmath as mp

mp.mp.prec = 256
B = mp.mpf(sys.argv[1]); m = int(sys.argv[2]); fmt = sys.argv[3]
rel = lambda c, x: (x + x**3 * sum(ci * x**(2*i) for i, ci in enumerate(c))) / mp.sin(x) - 1

# Remez on x in (0, B]: m unknowns + E -> m+1 reference points.
pts = [B * mp.sin(mp.pi / 2 * (k + 1) / (m + 1)) for k in range(m + 1)]
for it in range(40):
    A = [[x**3 * x**(2*i) / mp.sin(x) for i in range(m)] + [(-1)**k] for k, x in enumerate(pts)]
    b = [1 - x / mp.sin(x) for x in pts]
    sol = mp.lu_solve(mp.matrix(A), mp.matrix(b)); c = [sol[i] for i in range(m)]; E = sol[m]
    grid = [B * mp.mpf(i) / 4000 for i in range(1, 4001)]
    v = [rel(c, x) for x in grid]
    ext = [i for i in range(len(v)) if (i == 0 or abs(v[i]) >= abs(v[i-1])) and (i == len(v)-1 or abs(v[i]) >= abs(v[i+1]))]
    ext = sorted(ext, key=lambda i: -abs(v[i]))[:m + 1]
    new = sorted(grid[i] for i in ext)
    if len(new) == m + 1: pts = new
print("minimax |rel err| ~ 2^%.3f" % float(mp.log(abs(E), 2)))
def rnd(x):
    if fmt == 'f32':
        f = struct.unpack('<f', struct.pack('<f', float(x)))[0]; bits = struct.unpack('<I', struct.pack('<f', f))[0]
        return f, '0x%08X' % bits
    bits = struct.unpack('<Q', struct.pack('<d', float(x)))[0]; return float(x), '0x%016X' % bits
cr = []
for i, ci in enumerate(c):
    f, h = rnd(ci); cr.append(mp.mpf(f)); print("c%d = %s  %r  %s" % (2*i+3, mp.nstr(ci, 20), f, h))
grid = [B * mp.mpf(i) / 20000 for i in range(1, 20001)]
print("rounded coeffs: max |rel err| = 2^%.3f" % float(mp.log(max(abs(rel(cr, x)) for x in grid), 2)))
