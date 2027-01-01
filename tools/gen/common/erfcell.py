"""The data of the cell checks of `erff` and `erfcf` (`Mathri.Erf.CellC`, `Mathri.Erf.cellOK`), mirrored
in Python integers to find the fewest parts that pass. Used by tools/gen/erf/gen_erff_estrin.py and
tools/gen/erf/gen_erfcf_estrin.py.
"""
import os
import struct
import sys
from fractions import Fraction

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))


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


def _rnd(lo, hi, e):
    """`Mathri.Erf.ernd`."""
    return lo, hi, e + (max(abs(lo), abs(hi)) + e) / 2 ** 53 + Fraction(1, 2 ** 200)


def _mul(x, y):
    p = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]
    mx, my = max(abs(x[0]), abs(x[1])), max(abs(y[0]), abs(y[1]))
    return _rnd(min(p), max(p), x[2] * my + y[2] * mx + x[2] * y[2])


def _fma(x, y, z):
    """`Mathri.Erf.bfma2`: the product rounded, then the sum."""
    p = _mul(x, y)
    return _rnd(p[0] + z[0], p[1] + z[1], p[2] + z[2])


def rounding(cs, a, b):
    """The rounding error of `Mathri.Erf.Tr.est8` on [a, b] (`Mathri.Erf.Tr.bnd2`)."""
    h, c = (a, b, Fraction(0)), [(x, x, Fraction(0)) for x in cs]
    h2 = _mul(h, h)
    h4 = _mul(h2, h2)

    def quad(i):
        return _fma(h2, _fma(h, c[i + 3], c[i + 2]), _fma(h, c[i + 1], c[i]))
    return _fma(h4, quad(4), quad(0))[2]


def lows(low, r, m):
    """The lower bounds on the m pieces of [-r, r], multiples of 2^-80."""
    r = mp.mpf(r.numerator) / r.denominator
    return [int(low(-r + 2 * r * p / m, -r + 2 * r * (p + 1) / m) * mp.mpf(2) ** 80) - 2 ** 12 for p in range(m)]


def cert(ws, S, sg, k0, r, B, low, e0):
    """The data of a cell's check (`Mathri.Erf.CellC`), with the fewest pieces and parts that pass: the function
    `k0 + sg·erf` on `[-r, r]` around the center, erf given by S within e0; low(a, b) bounds its magnitude."""
    n = max(len(S), 8)
    A = [(dq(ws[k]) if k < 8 else 0) - sg * Fraction(S[k], 2 ** 100) - (k0 if k == 0 else 0)
         for k in range(n)]
    A = [a * 2 ** 160 for a in A]
    assert all(a.denominator == 1 for a in A)
    A = [a.numerator for a in A]
    cs, r = [dq(w) for w in ws], Fraction(r)
    m, L = 1, None
    while L is None or any(rounding(cs, -r + 2 * r * Fraction(p, m), -r + 2 * r * Fraction(p + 1, m)) + e0 >
                           B * Fraction(9 * L[p], 2 ** 84) for p in range(m)):
        m = m if L is None else 2 * m
        assert m <= 64
        L = lows(low, r, m)
    s = 0
    while 2 ** s * r < m:
        s += 1
    while True:
        q = int(2 ** s * r) // m
        if all(cheb_ok(A, 160, s, m * q, B * Fraction(7 * L[p], 2 ** 84), p * q + t)
               for p in range(m) for t in range(q)):
            break
        s += 1
        assert s < 14

    def lst(v):
        return '[' + ', '.join(map(str, v)) + ']'
    return f'⟨{s}, {m}, {q},\n    {lst(S)},\n    {lst(A)},\n    {lst(L)}⟩'
