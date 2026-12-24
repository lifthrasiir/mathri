"""The data of the cell checks of `erff` and `erfcf` (`Mathri.Erf.CellC`, `Mathri.Erf.cellOK`), mirrored
in Python integers to find the fewest parts that pass. Used by tools/gen_erff_estrin.py and
tools/gen_erfcf_estrin.py.
"""
import os
import struct
import sys
from fractions import Fraction

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanmod import as_module  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def put(path, text):
    path = os.path.join(ROOT, path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write(as_module(text))


def taylor(x, n=12):
    """erf around x, multiples of 2^-100."""
    g = [2 / mp.sqrt(mp.pi) * mp.exp(-x * x)]
    for k in range(n - 2):
        g.append((-2 * x * g[k] - 2 * (g[k - 1] if k else 0)) / (k + 1))
    return [int(mp.nint(v * mp.mpf(2) ** 100))
            for v in [mp.erf(x)] + [v / (k + 1) for k, v in enumerate(g)]]


def dq(w):
    return Fraction(struct.unpack('<d', struct.pack('<Q', w))[0])


def cheb(c, v, a):
    """`Mathri.Erf.chebZ`."""
    e = []
    for x in reversed(a):
        n = [c * y for y in e] + [0]
        for k, y in enumerate(e):
            n[k + 1] += 2 * v * y if k == 0 else v * y
            if k:
                n[k - 1] += v * y
        n[0] += x
        e = n
    return e


def cheb_ok(A, K, s, n, e, t):
    """`Mathri.Erf.chebZOK`."""
    d = len(A)
    a = [x * 2 ** ((s + 1) * (d - 1 - k)) for k, x in enumerate(A)]
    z = sum(map(abs, cheb(2 * (2 * t + 1 - n), 1, a)))
    return z * 2 ** (s + 1) <= e * 2 ** (K + (s + 1) * d)


def cert(ws, S, sg, k0, r, B, low, m):
    """The data of a cell's check (`Mathri.Erf.CellC`), with the fewest parts that pass: the function
    `k0 + sg·erf` on `[-r, r]` around the center, erf given by S; low(a, b) bounds its magnitude."""
    n = max(len(S), 8)
    A = [(dq(ws[k]) if k < 8 else 0) - sg * Fraction(S[k], 2 ** 100) - (k0 if k == 0 else 0)
         for k in range(n)]
    A = [a * 2 ** 160 for a in A]
    assert all(a.denominator == 1 for a in A)
    A = [a.numerator for a in A]
    L = [int(low(mp.mpf(-r + 2 * r * p / m), mp.mpf(-r + 2 * r * (p + 1) / m)) * mp.mpf(2) ** 80) - 2 ** 12
         for p in range(m)]
    s = 0
    while 2 ** s * r < m:
        s += 1
    while True:
        q = int(2 ** s * r) // m
        if all(cheb_ok(A, 160, s, m * q, B * Fraction(L[p], 2 ** 81), p * q + t)
               for p in range(m) for t in range(q)):
            break
        s += 1
        assert s < 14

    def lst(v):
        return '[' + ', '.join(map(str, v)) + ']'
    return f'⟨{s}, {m}, {q},\n    {lst(S)},\n    {lst(A)},\n    {lst(L)}⟩'
