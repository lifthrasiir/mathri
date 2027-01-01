"""The rows of the first stages of the binary64 `erf_cr` and `erfc_cr` (`Mathri.Erf.rowKer`): the
polynomials, and the data of their checks (`Mathri.Erf.polyOK`, `Mathri.Erf.rowOK`,
`Mathri.Erf.zeroOK`), with the bounds of the rounding errors as `Mathri.IR.SL.absRun` computes them, for the forms
with and without FMA at once.
Used by tools/gen/erf/gen_erf_row.py and tools/gen/erf/gen_erfc_row.py.
"""
import os
import sys
from fractions import Fraction as Q

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cellfit import fit, word  # noqa: E402
from erfcell import cheb_ok, dq, taylor  # noqa: E402

B = 256
R = Q(1, 32)
ONE = Q(1)


def dd(x):
    """x as a double-double."""
    h = float(x)
    return [word(h), word(float(x - mp.mpf(h)))]


def poly(j):
    """The words c1h, c1l, k0, ..., k7 of the row j."""
    mp.mp.prec = 260
    c = mp.mpf(j) / 16
    c0, c1 = mp.erf(c), 2 / mp.sqrt(mp.pi) * mp.exp(-c * c)
    r = mp.mpf(1) / 32
    if j == 0:
        k = fit(lambda z: (mp.erf(z) - c1 * z) / z ** 2, abs, r, [1, 3, 5, 7], npts=32, it=12)
    else:
        k = fit(lambda z: (mp.erf(c + z) - c0 - c1 * z) / z ** 2, lambda z: mp.mpf(1), r, range(8),
                npts=20, it=10)
    return dd(c1) + [word(k.get(n, 0.0)) for n in range(8)]


# Mathri.IR.SL.Bound: a value is (m, l, e, p, g)

def up(n, k):
    return (n + 2 ** k - 1) >> k


def zero(a):
    return a[0] == 0 and a[2] == 0


def lower(R, q, a):
    m, l, e, p, g = a
    if p == q:
        return a
    d = max(p - q, 0)
    return (up(m * R ** d, 256 * d), 0, up(e * R ** d, 256 * d), q, g)


def com(a, b):
    return b[3] if zero(a) else a[3] if zero(b) else min(a[3], b[3])


def add_x(R, a, b):
    p = com(a, b)
    x, y = lower(R, p, a), lower(R, p, b)
    return (x[0] + y[0], max(x[1] - y[0], y[1] - x[0], 0), x[2] + y[2], p, max(a[4], b[4]))


def mul_x(a, b):
    return (up(a[0] * b[0], B), (a[1] * b[1]) >> B, up(a[2] * (b[0] + b[2]) + a[0] * b[2], B),
            a[3] + b[3], a[4] + b[4])


def rnd(cfg, a):
    R, L = cfg
    m, l, e, p, g = a
    x = lower(R, 0, a)
    if zero(a) or (g < 1074 and (x[0] + x[2]) << g <= 2 ** 309):
        return (m, l, e, p, min(g, 1074))
    assert m + e <= 2 ** 1200 and 256 + L * p <= 900
    d = (2 ** ((m + e).bit_length() - 1) >> 53) + 2 if p == 0 else ((m + e) >> 53) + 2
    return (m, l, e + d, p, min(g, 1074))


def low(cfg, a):
    return min(a[4], 256 + cfg[1] * a[3]) if a[2] < a[1] else a[4]


def split(a, r):
    """The error (the later value), and the rounded value."""
    return (r[2], 0, a[2], a[3], r[4]), (a[0] + r[2], max(a[1] - r[2], 0), 0, a[3], r[4])


def cst(w):
    if w == 0:
        return (0, 0, 0, 0, 0)
    E, M = (w >> 52) % 2048, 2 ** 52 + w % 2 ** 52
    t = (M & -M).bit_length() - 1
    t = min(t, 52)
    assert 0 < E < 2047
    return (up(M * 2 ** E, 819), (M * 2 ** E) >> 819, 0, 0, 1075 - (E + t))


def ker(cfg, z, ws):
    """`Mathri.Erf.rowKerOK`: the bounds of `l` with FMA."""
    R = cfg[0]
    c1h, c1l, k0, k1, k2, k3, k4, k5, k6, k7, h0, h1 = map(cst, ws)

    def mul(a, b):
        return rnd(cfg, mul_x(a, b))

    def fma(a, b, c):
        return rnd(cfg, add_x(R, mul_x(a, b), c))

    def add(a, b):
        return rnd(cfg, add_x(R, a, b))
    z2 = mul(z, z)
    z4 = mul(z2, z2)
    b1 = fma(z2, fma(z, k7, k6), fma(z, k5, k4))
    b0 = fma(z2, fma(z, k3, k2), fma(z, k1, k0))
    q = fma(z4, b1, b0)
    x = mul_x(z, c1h)
    assert zero(z) or zero(c1h) or low(cfg, z) + low(cfg, c1h) <= 900
    pe, p = split(x, rnd(cfg, x))
    c = com(h0, p)
    a_, b_ = lower(R, c, h0), lower(R, c, p)
    assert zero(h0) or zero(p) or b_[0] + b_[2] + a_[2] + 1 <= a_[1]
    x = add_x(R, h0, p)
    e, _ = split(x, rnd(cfg, x))
    t = add(e, add(pe, fma(z, c1l, h1)))
    return fma(mul(z, z), q, t)


def ker_nf(cfg, z, ws):
    """`Mathri.Erf.rowKerOKN`: the bounds of `l` without FMA, Dekker's error of `pe` below one unit."""
    R = cfg[0]
    c1h, c1l, k0, k1, k2, k3, k4, k5, k6, k7, h0, h1 = map(cst, ws)

    def mul(a, b):
        return rnd(cfg, mul_x(a, b))

    def add(a, b):
        return rnd(cfg, add_x(R, a, b))

    def fma(a, b, c):
        return add(mul(a, b), c)
    x = mul_x(z, c1h)
    pe, p = split(x, rnd(cfg, x))
    pe = (pe[0], pe[1], pe[2] + 1, pe[3], 1074)
    z2 = mul(z, z)
    z4 = mul(z2, z2)
    b1 = fma(z2, fma(z, k7, k6), fma(z, k5, k4))
    b0 = fma(z2, fma(z, k3, k2), fma(z, k1, k0))
    q = fma(z4, b1, b0)
    t2 = add(pe, fma(z, c1l, h1))
    ml = mul(mul(z, z), q)
    x = add_x(R, h0, p)
    e, _ = split(x, rnd(cfg, x))
    return add(ml, add(e, t2))


def ker2(cfg, z, ws, p):
    """The bounds `Er` and `Lm` of both forms, in units `ρ^p`."""
    ls = [ker(cfg, z, ws), ker_nf(cfg, z, ws)]
    assert all(l[3] == p for l in ls)
    return max(l[2] for l in ls), max(l[0] + l[2] for l in ls)


CFG, Z = (2 ** 256, 0), (2 ** 251, 0, 0, 0, 112)
CFG0, Z0 = (2 ** 251, 30), (2 ** 256, 2 ** 256, 0, 1, 112)


def pabs(p, r):
    return sum(abs(c) * r ** k for k, c in enumerate(p))


def test_const(E, lo):
    """The least constant of the rounding test (as a word): 2^54·1.001·E·C < (C - 1)·lo."""
    k = 2 ** 54 * Q(1001, 1000) * E / lo
    assert k < Q(1, 2), float(k)
    w = word(float(1 / (1 - k)))
    while not k * dq(w) < dq(w) - 1:
        w += 1
    return w


def poly_cert(j, ws):
    """`Mathri.Erf.RowC`, erf(j/16) as it has it, and the polynomial's error."""
    S = taylor(mp.mpf(j) / 16, 15)
    p = [Q(0), dq(ws[0]) + dq(ws[1])] + [dq(w) for w in ws[2:10]]
    n = max(len(p), len(S))
    d = [(p[k] if k < len(p) else 0) - (Q(S[k], 2 ** 100) if 0 < k < len(S) else 0) for k in range(n)]
    A = [round(x * 2 ** 160) for x in d]
    while A and abs(A[-1]) * R ** (len(A) - 1) < 2 ** 70:
        A.pop()
    A = A or [0]
    P = 2 ** 26
    while not cheb_ok(A, 160, 5, 1, Q(P, 2 ** 100), 0):
        P += P // 16
    return (f'⟨[{", ".join(map(str, S))}],\n    [{", ".join(map(str, A))}], {P}⟩', Q(S[0], 2 ** 100),
            Q(P, 2 ** 100) + Q(1, 2 ** 73))


def fn_cert(k0, sg, ws, s0, eP):
    """`Mathri.Erf.RowF` of a row of `k0 + sg·erf` and the constant of its test."""
    Er, Lm = ker2(CFG, Z, ws, 0)
    E = -(-(Q(Er, 2 ** 256) + abs(dq(ws[10]) + dq(ws[11]) - (k0 + sg * s0)) + eP) * 2 ** 100 // 1)
    p = [Q(0), dq(ws[0]) + dq(ws[1])] + [dq(w) for w in ws[2:10]]
    lo = (abs(k0 + sg * s0) - pabs(p, R) - eP) * 2 ** 100 // 1
    assert lo > 0 and Q(Lm, 2 ** 256) <= Q(lo, 2 ** 103)
    return f'⟨{Er}, {Lm}, {E}, {lo}⟩', test_const(Q(E, 2 ** 100), Q(lo, 2 ** 100))


def zero_cert(ws, e1):
    """The same for the row of `erf` at zero, relative to `|z|`."""
    Er, Lm = ker2(CFG0, Z0, ws, 1)
    E = -(-(Q(Er, 2 ** 256) + e1) * 2 ** 100 // 1)
    p = [Q(0)] + [dq(ws[k]) for k in (3, 5, 7, 9)]
    lo = (dq(ws[0]) + dq(ws[1]) - e1 - pabs(p, Q(1, 1024))) * 2 ** 100 // 1
    return f'⟨{Er}, {Lm}, {E}, {lo}⟩', test_const(Q(E, 2 ** 100), Q(lo, 2 ** 100))
