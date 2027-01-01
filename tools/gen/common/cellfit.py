"""Polynomials for the cells of the table programs: relative minimax fits (Lawson's iteration on
Chebyshev points), their coefficients rounded to binary64 one after the other, each before the next fit.
Used by tools/gen/erf/gen_erff_estrin.py and the like; needs mpmath.
"""
import struct

import mpmath as mp

mp.mp.prec = 160


def word(v):
    return struct.unpack('<Q', struct.pack('<d', float(v)))[0]


def _lsq(xs, ys, ws, pw):
    n = len(pw)
    A, b = mp.zeros(n), mp.zeros(n, 1)
    P = [[x ** k for k in pw] for x in xs]
    for p, y, w in zip(P, ys, ws):
        for i in range(n):
            t = w * p[i]
            b[i] += t * y
            for j in range(i, n):
                A[i, j] += t * p[j]
    for i in range(n):
        for j in range(i):
            A[i, j] = A[j, i]
    c = mp.lu_solve(A, b)
    return [c[i] for i in range(n)]


def _lawson(xs, ys, sc, pw, it):
    w, best = [1 / s ** 2 for s in sc], None
    for _ in range(it):
        c = _lsq(xs, ys, w, pw)
        e = [abs(sum(ci * x ** k for ci, k in zip(c, pw)) - y) / s for x, y, s in zip(xs, ys, sc)]
        m = max(e)
        if best is None or m < best[0]:
            best = (m, c)
        w = [wi * (ei / m + mp.mpf(10) ** -6) for wi, ei in zip(w, e)]
        t = max(w)
        w = [a / t for a in w]
    return best


def fit(f, scale, r, powers, fixed=None, npts=None, it=25, rounds=3):
    """Coefficients {power: binary64} of a polynomial close to f on [-r, r], the error relative to
    scale; `fixed` gives some of them. The first `rounds` are rounded with a new fit after each."""
    n = npts or 4 * len(powers)
    xs = [r * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    out = dict(fixed or {})
    todo = [k for k in powers if k not in out]
    ys = [f(x) - sum(mp.mpf(v) * x ** k for k, v in out.items()) for x in xs]
    sc = [scale(x) for x in xs]
    k0 = 0
    while todo:
        _, c = _lawson(xs, ys, sc, todo, it if k0 < rounds else 1)
        done = []
        for i in ([0] if k0 < rounds else range(len(todo))):
            v, k = float(c[i]), todo[i]
            out[k] = v
            done.append(k)
            ys = [y - mp.mpf(v) * x ** k for x, y in zip(xs, ys)]
        todo = [k for k in todo if k not in done]
        k0 += 1
    return out
