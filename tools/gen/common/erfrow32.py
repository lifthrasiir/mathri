"""The rows of the binary32 `pN` tiers of `erff` and `erfcf` (`Mathri.Erf.Row32`): relative minimax
polynomials of low degree with binary32 coefficients, and the data of their checks
(`Mathri.Erf.CellC`, `Mathri.Erf.cell32OK`), with the bounds of the rounding errors as
`Mathri.Erf.Tr.bnd32` computes them. Used by tools/gen/erf/gen_erf_row32.py.
"""
import os
import struct
import sys
from fractions import Fraction as Q

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cellfit import _lawson  # noqa: E402
from erfcell import cheb_ok, taylor  # noqa: E402

R = Q(1, 32)
E0 = Q(1, 2 ** 40)


def f32(v):
    return struct.unpack('<f', struct.pack('<f', float(v)))[0]


def word32(v):
    return struct.unpack('<I', struct.pack('<f', float(v)))[0]


def dq32(w):
    return Q(struct.unpack('<f', struct.pack('<I', w))[0])


def fit32(f, powers, it=25, r=mp.mpf(1) / 32):
    """Words of the binary32 coefficients of `powers`, rounded one after the other, each before the
    next fit, the error relative to |f| on [-r, r]."""
    n = 32
    xs = [r * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    ys = [f(x) for x in xs]
    sc = [abs(y) for y in ys]
    out, todo = {}, list(powers)
    while todo:
        _, c = _lawson(xs, ys, sc, todo, it)
        k = todo.pop(0)
        out[k] = f32(c[0])
        ys = [y - mp.mpf(out[k]) * x ** k for x, y in zip(xs, ys)]
    return [word32(out[k]) if k in out else 0 for k in range(max(powers) + 1)]


# Mathri.Erf.Tr.bnd32: a bound is (lo, hi, e)

def _rnd(lo, hi, e):
    return lo, hi, e + (max(abs(lo), abs(hi)) + e) / 2 ** 24 + Q(1, 2 ** 150)


def _fma(x, y, z):
    """x·y + z, the product rounded, then the sum: what bounds the form with FMA too."""
    p = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]
    mx, my = max(abs(x[0]), abs(x[1])), max(abs(y[0]), abs(y[1]))
    lo, hi, e = _rnd(min(p), max(p), x[2] * my + y[2] * mx + x[2] * y[2])
    return _rnd(lo + z[0], hi + z[1], e + z[2])


def bnd(a, b, cs):
    """The rounding error of `Tr.cub` (four coefficients) or `Tr.lin` (two) on [a, b]."""
    h, c = (a, b, Q(0)), [(x, x, Q(0)) for x in cs]
    if len(cs) == 2:
        return _fma(h, c[1], c[0])[2]
    return _fma(h, _fma(h, _fma(h, c[3], c[2]), c[1]), c[0])[2]


def cert32(ws, c, k0, sg, rho, low):
    """`Mathri.Erf.CellC` of the row `ws` of `k0 + sg·erf` around `c`, with the fewest pieces and parts
    that pass, or None; low(a, b) bounds the function's magnitude on a piece."""
    S = taylor(c, 9)
    cs = [dq32(w) for w in ws]
    n = max(len(S), len(cs))
    A = [((cs[k] if k < len(cs) else 0) - (sg * Q(S[k], 2 ** 100) if k < len(S) else 0) -
          (k0 if k == 0 else 0)) * 2 ** 160 for k in range(n)]
    assert all(a.denominator == 1 for a in A)
    A = [a.numerator for a in A]
    for m in (1, 2, 4, 8, 16, 32, 64):
        ends = [-R + 2 * R * Q(p, m) for p in range(m + 1)]
        L = [int(low(mp.mpf(a.numerator) / a.denominator, mp.mpf(b.numerator) / b.denominator) *
                 mp.mpf(2) ** 80) - 2 ** 26 for a, b in zip(ends, ends[1:])]
        rest = [rho * Q(L[p], 2 ** 80) - E0 - bnd(ends[p], ends[p + 1], cs) for p in range(m)]
        if min(rest) <= 0:
            continue
        for s in range(5, 12):
            if 2 ** s < 32 * m or (2 ** s // 32) % m:
                continue
            q = 2 ** s // 32 // m
            if all(cheb_ok(A, 160, s, m * q, rest[p], p * q + t) for p in range(m) for t in range(q)):
                def lst(v):
                    return '[' + ', '.join(map(str, v)) + ']'
                return f'⟨{s}, {m}, {q}, {lst(S)},\n    {lst(A)},\n    {lst(L)}⟩'
    return None
