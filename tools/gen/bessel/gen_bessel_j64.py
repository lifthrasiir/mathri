#!/usr/bin/env python3
"""Write the data and the certificates of the binary64 Bessel functions of the first and the second kind (docs/besselj.md).

A row holds its center `c`, the function and its derivative there as pairs, and the 11 coefficients of
`(f(c + z) - f(c) - z·f'(c))/z²`, interpolated at Chebyshev nodes; `c` is the binary64 number next to the zero of the row, if
it has one. The certificate of a row (`Cell` of Mathri/Special/BesselJ/F64/Tab.lean) holds the window of `z` and the bounds that
Lean checks.

    .venv-win/Scripts/python.exe -X utf8 tools/gen/bessel/gen_bessel_j64.py rows
    .venv-win/Scripts/python.exe -X utf8 tools/gen/bessel/gen_bessel_j64.py far
"""
import math
import os
import re
import sys
from fractions import Fraction as Q

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_bessel_j as g  # noqa: E402
from gen_bessel_j import add, comp, deriv, l1, mulLin, smul, w64  # noqa: E402

mp.mp.prec = 400
PI = mp.pi
K, NS, NL, S = 190, 100, 90, 10
U = 1 << 256
FN = dict(g.FN)
GB = g.lin(1, 0, 2 ** (280 - K), g.G280, g.G280)
T2 = (int(mp.nint(2 / PI * mp.mpf(2) ** K)), 2)


def fq(w):
    """The value of a word."""
    if w == 0:
        return Q(0)
    e, m, s = w >> 52 & 2047, (w & (1 << 52) - 1) + (1 << 52), w >> 63
    return (-1) ** s * m * Q(2) ** (e - 1075)


def pair(v):
    h = float(v)
    return [w64(h), w64(v - mp.mpf(h))]


# the rounding errors, as Mathri.IR.SL.absRun: (m, l, e) in units of 2^-256

def up(n, k):
    return -(-n >> k)


def rnd(a):
    m, l, e = a
    if m == 0 and e == 0:
        return a
    return m, l, e + (1 << (m + e).bit_length() - 1 >> 53) + 2


def mulX(a, b):
    return up(a[0] * b[0], 256), a[1] * b[1] >> 256, up(a[2] * (b[0] + b[2]) + a[0] * b[2], 256)


def addX(a, b):
    return a[0] + b[0], max(a[1] - b[0], b[1] - a[0], 0), a[2] + b[2]


def cst(w):
    v = abs(fq(w)) * U
    return math.ceil(v), math.floor(v), 0


def ker(z, ws):
    """The least `Er` of `kerOK`."""
    k = [cst(w) for w in ws]
    P = z[0] * k[2][0] // U + 1
    pe, e = (P // 2 ** 53 + 2, 0, 1 << 60), ((k[0][0] + 2 * P) // 2 ** 53 + 2, 0, 0)
    r = []
    for fma in (True, False):
        def ma(x, y, t):
            return rnd(addX(mulX(x, y) if fma else rnd(mulX(x, y)), t))
        z2 = rnd(mulX(z, z))
        z4 = rnd(mulX(z2, z2))
        a = [ma(z, k[5 + 2 * i], k[4 + 2 * i]) for i in range(5)]
        b3, b2, b1 = ma(z2, k[14], a[4]), ma(z2, a[3], a[2]), ma(z2, a[1], a[0])
        q = ma(z4, ma(z4, b3, b2), b1)
        t3 = rnd(addX(e, rnd(addX(pe, ma(z, k[3], k[1])))))
        r.append(ma(z2, q, t3)[2])
    return max(r)


def rel(kk, n, ws):
    """The least `Er` of `relOK kk n`: bounds in units of `|z|^p`, `|z| <= 2^-kk`."""
    R = 1 << 256 - kk

    def low(a, p):
        if a[3] == p:
            return a
        k = a[3] - p
        return up(a[0] * R ** k, 256 * k), 0, up(a[2] * R ** k, 256 * k), p

    def rn(a):
        m, l, e, p = a
        if m == 0 and e == 0:
            return a
        return m, l, e + ((1 << (m + e).bit_length() - 1 >> 53) if p == 0 else m + e >> 53) + 2, p

    def mul(a, b):
        return mulX(a[:3], b[:3]) + (a[3] + b[3],)

    def ad(a, b):
        p = b[3] if not (a[0] or a[2]) else a[3] if not (b[0] or b[2]) else min(a[3], b[3])
        return addX(low(a, p)[:3], low(b, p)[:3]) + (p,)
    k = [cst(w) + (0,) for w in ws]
    P, H = k[2][0], k[0][0] << n
    k[1] = (k[1][0] << n, 0, 0, 1)
    z = (U, U, 0, 1)
    pe, e = (P // 2 ** 53 + 2, 0, 1 << 60, 1), ((H + 2 * P) // 2 ** 53 + 2, 0, 0, 1)
    r = []
    for fma in (True, False):
        def ma(x, y, t):
            return rn(ad(mul(x, y) if fma else rn(mul(x, y)), t))
        z2 = rn(mul(z, z))
        z4 = rn(mul(z2, z2))
        a = [ma(z, k[5 + 2 * i], k[4 + 2 * i]) for i in range(5)]
        b3, b2, b1 = ma(z2, k[14], a[4]), ma(z2, a[3], a[2]), ma(z2, a[1], a[0])
        q = ma(z4, ma(z4, b3, b2), b1)
        v = ma(z2, q, rn(ad(e, rn(ad(pe, ma(z, k[3], k[1]))))))
        assert v[3] == 1
        r.append(v[2])
    return max(r)


def supL(s, b, a, p):
    """The least bound that `supL` accepts."""
    return -(-l1(comp(s, b, a, p)) >> s * (len(p) - 1))


def cuts(s, lw, hw, qq, need):
    """Pieces of `[lw, hw]` where `|qq| >= need`, for `lowL`."""
    out, todo = [], [(lw, hw)]
    while todo:
        x, y = todo.pop()
        y += (x + y) % 2
        b, a = (x + y) // 2, (y - x) // 2
        M = int(sum(c * Q(b, 2 ** s) ** i for i, c in enumerate(qq)))
        if abs(M) - supL(s, b, a, add(qq, [-M])) >= need:
            out.append((b, a, M))
        elif y - x <= 3:
            return None
        else:
            h = (x + y) // 2
            todo += [(h, y), (x, h)]
    return out


class Cell:
    """The certificate of a row `ws` (its words after the center) with the Taylor polynomial `q`, `z` between `lw` and `hw`, and
    `0` or a multiple of `2^-zero` if the row has a zero. The error of a row with a zero is at most `|F|/X`; with `rx`, that of
    the others too."""

    def __init__(self, ws, q, B, r, lw, hw, zero, gr=0, s=S, nc=False, X=1 << 54, rx=False):
        hw += (lw + hw) % 2
        b, w = (lw + hw) // 2, (hw - lw) // 2
        cf = [math.floor((fq(ws[2]) + fq(ws[3])) * 2 ** K)] + [math.floor(fq(x) * 2 ** K) for x in ws[4:]]
        Es = g.supE(s, b, w, [x >> K - 100 for x in add(q[1:], smul(-1, cf))])
        E = Es + 2 << K - 100
        d = abs(math.floor((fq(ws[0]) + fq(ws[1])) * 2 ** K) - q[0]) + 1 + r
        m = abs(b) + abs(w)
        assert 2 * m <= 2 ** s

        def erK(e):
            return e // 2 ** (256 - K) + 1
        us, Ez, k = [], 0, 0
        if zero:
            Er = ker((0, 0, 0), ws)
            assert nc or (erK(Er) + d) * X + r <= abs(q[0]), 'center'
            u = m
            mm = 0
            while u > 2 ** (s - 4):
                v = max(2 ** (s - 4), u * 27 // 32)
                e = ker((u << 256 - s, v << 256 - s, 0), ws)
                us.append((v, e))
                n = ((erK(e) + d) * X + abs(q[0]) + r) * 2 ** s + v * ((E + B + 2) * X + B + 2 ** (K - 39))
                mm = max(mm, -(-n // (v << K - 40)))
                u = v
            k = 4
            Ez = rel(k, zero, ws)
            n = (d * X + abs(q[0]) + r) * 2 ** zero + (erK(Ez) + E + B + 2) * X + B + 2 ** (K - 39)
            mm = max(mm, -(-n >> K - 40))
            self.v = mm / 2 ** 40 / abs(q[1] / 2 ** K)
            qq = [x >> K - 40 for x in q[1:]]
        else:
            Er = ker((m << 256 - s, 0, 0), ws)
            T = (erK(Er) + d) * 2 ** s + m * (E + B + 2)
            if rx:
                mm = -(-(T * X + ((1 << K - 39) + r + B) * 2 ** s) >> s + K - 40)
            while not rx and T << k + 54 <= 1 << K + s:
                k += 1
            assert rx or T << k + 53 <= 1 << K + s
            mm = mm if rx else -(-((1 << K) + ((1 << K - 39) + r + B << k)) >> K - 40 + k)
            self.v = 0
            qq = [x >> K - 40 for x in q]
        pc = cuts(s, lw, hw, qq, mm)
        assert pc, ('no lower bound', k, self.v)
        self.k = k
        self.txt = (f'⟨{s}, {b}, {w}, {Es}, {Er}, {k}, {mm}, [{", ".join(f"({x}, {y}, {v})" for x, y, v in pc)}]⟩, '
                    f'[{", ".join(f"({x}, {y})" for x, y in us)}], {Ez}, {"true" if zero else "false"}, {zero or gr}')


def taylor(name, F, ca, j, lw, hw):
    """`n`, `R`, the Taylor polynomial of a row and its bounds `B`, `r`."""
    M = 2 ** j
    hw += (lw + hw) % 2
    b, w = (lw + hw) // 2, (hw - lw) // 2
    F0, F1 = F
    n = 12
    while True:
        t = [F0[0], -F1[0]]
        for k in range(n):
            t.append(-((M * ((k + 1) ** 2 * t[k + 1] + (t[k - 1] if k else 0)) + ca * t[k]) // (ca * (k + 1) * (k + 2))))
        p1 = deriv(t)
        R = supL(S, b, w, add(mulLin(ca, M, add(deriv(p1), t)), smul(M, p1)))
        if R // M < 2 ** (K - 75) or n > 40:
            break
        n += 1
    q = smul(-1, deriv(t)) if name[1] == '1' else t
    r = max(F0[1], F1[1])
    return n, R, q, 63 * r + 44 * (R // M + 1), r


def words(name, lo, hi):
    """The row on `[lo, hi]`: center, words, whether it has a zero."""
    f = FN[name]
    zero = f(lo) * f(hi) < 0
    c = mp.findroot(f, (lo, hi), solver='anderson', tol=1e-60) if zero else (lo + hi) / 2
    c = mp.mpf(float(c))
    f0, f1 = f(c), g.d1(name, c)
    f2 = -(f1 / c + (1 - int(name[1]) / c ** 2) * f0) / 2
    h = g.interp(lambda t: (f(c + t) - f0 - t * f1) / t ** 2 if abs(t) > 1e-40 else f2, g.nodes(lo - c, hi - c, 11))
    return c, pair(f0) + pair(f1) + [w64(v) for v in h], zero


def solve(name, lo, hi):
    mp.mp.prec = 400
    c, ws, zero = words(name, lo, hi)
    fr = Q(*float(c).as_integer_ratio())
    j = fr.denominator.bit_length() - 1
    ca = fr.numerator
    F = g.cenJ(K, NS, j, ca) if name[0] == 'J' else g.cenY(K, NS, NL, ca.bit_length() - 1, j, ca, GB, T2)
    lw, hw = math.floor((lo - c) * 2 ** S), math.ceil((hi - c) * 2 ** S)
    n, R, q, B, r = taylor(name, F, ca, j, lw, hw)
    gr = 52 - math.floor(mp.log(lo, 2))
    C = Cell(ws, q, B, r, lw, hw, gr if zero else 0, gr)
    return [w64(c)] + ws, f'⟨{ca}, {j}, {n}, {R}, {C.txt}⟩', zero, C


def lat(lo, hi, c):
    """The window of `z` in units of `2^-S`."""
    return math.floor((lo - c) * 2 ** S), math.ceil((hi - c) * 2 ** S)


def pull(s, b, a, p):
    return [x >> s * (len(p) - 1) for x in comp(s, b, a, p)]


def serP(n):
    """The number of terms of the series of `J_n` on `[-1, 1]` and the polynomial, as in Mathri/Special/BesselJ/F64/Ser.lean."""
    ic = lambda k: Q(1, math.factorial(k) * math.factorial(k + n))  # noqa: E731
    N = 1
    while 2 * 2 ** K * ic(N) > 4 ** N:
        N += 1
    p = [0] * n
    for k in range(N):
        p += [math.floor(2 ** K * ic(k) * Q(-1, 4) ** k / 2 ** n), 0]
    return N, p


def row0(f, d0, hi):
    """The words of the row about 0, for `f(0)` and `f'(0)`."""
    h = g.interp(lambda t: (f(t) - f(mp.mpf(0)) - t * d0) / t ** 2, g.nodes(mp.mpf(0), hi, 11))
    return pair(f(mp.mpf(0))) + pair(d0) + [w64(v) for v in h]


SL = mp.mpf(1) / 2 ** 20


def solveS(name, i):
    """The rows 0 and 1 of `J`, by the series."""
    mp.mp.prec = 400
    n = int(name[1])
    lo, hi = ends(name, i)
    N, p = serP(n)
    if i == 0:
        ws = row0(FN[name], mp.mpf(n) / 2, hi)
        C = Cell(ws, pull(0, 0, 1, p), 0, N + 3, *lat(-SL, hi + SL, 0), 60 if n else 0, 1074, nc=True)
        return [0] + ws, f'⟨0, 0, {N}, 0, {C.txt}⟩'
    c, ws, _ = words(name, lo, hi)
    fr = Q(*float(c).as_integer_ratio())
    j, ca = fr.denominator.bit_length() - 1, fr.numerator
    C = Cell(ws, pull(j, ca, 2 ** j, p), 0, N + 3, *lat(lo - SL, hi + SL, c), 0, 52 - math.floor(mp.log(lo - SL, 2)))
    return [w64(c)] + ws, f'⟨{ca}, {j}, {N}, 0, {C.txt}⟩'


XJ, TP = 17 << 50, 200


def solveP(i):
    """The row `i` of `J_1(πa)`."""
    mp.mp.prec = 400
    lo, hi = mp.mpf(max(2 * i - 1, 0)) / 16, mp.mpf(2 * i + 1) / 16
    f = lambda a: mp.besselj(1, PI * a)  # noqa: E731
    zero = i > 0 and f(lo) * f(hi) < 0
    c = mp.findroot(f, (lo, hi), solver='anderson', tol=1e-60) if zero else mp.mpf(i) / 8
    c = mp.mpf(float(c))
    x = PI * c
    if i:
        f0 = f(c)
        d = (mp.besselj(0, x) - f0 / x) * PI
        f2 = -(d / PI / x + (1 - 1 / x ** 2) * f0) / 2 * PI ** 2
        h = g.interp(lambda t: (f(c + t) - f0 - t * d) / t ** 2 if abs(t) > 1e-40 else f2, g.nodes(lo - c, hi - c, 11))
        ws = pair(f0) + pair(d) + [w64(v) for v in h]
    else:
        ws = row0(f, PI / 2, hi)
    lw, hw = lat(lo, hi, c)
    hw += (lw + hw) % 2
    # the center of `J_1` and its window
    j = 60 if i else 0
    a = int(mp.nint(x * 2 ** j))
    D = int(mp.nint((x - mp.mpf(a) / 2 ** j) * mp.mpf(2) ** TP))
    A = int(mp.nint(PI * mp.mpf(2) ** TP))
    z0, z1 = [mp.mpf(D) / mp.mpf(2) ** TP + PI * v / 2 ** S for v in (lw, hw)]
    e = mp.mpf(2) ** -190
    s1 = S if i else S - 1
    l1_, h1_ = math.floor((z0 - e) * 2 ** s1), math.ceil((z1 + e) * 2 ** s1)
    h1_ += (l1_ + h1_) % 2
    b1, w1 = (l1_ + h1_) // 2, (h1_ - l1_) // 2
    if i < 2:
        n, p = serP(1)
        R, T, B, r = 0, pull(j, a, 2 ** j, p), 0, n + 3
    else:
        n, R, T, B, r = taylor('J1', g.cenJ(K, NS, j, a), a, j, l1_, h1_)
    q = pull(TP, D, A, T)
    r += 34 * (abs(D) + 1) * B // 2 ** TP + 15
    gr = 52 - math.floor(mp.log(lo, 2)) if i else 28
    C = Cell(ws, q, 4 * B, r, lw, hw, gr if zero or i == 0 else 0, gr, nc=i == 0, X=XJ, rx=True)
    fr = Q(*float(c).as_integer_ratio())
    jc = fr.denominator.bit_length() - 1
    return [w64(c)] + ws, (f'⟨⟨{a}, {j}, {n}, {R}, ⟨{s1}, {b1}, {w1}, 0, 0, 0, 0, []⟩, [], 0, false, 0⟩,\n      '
                           f'⟨{fr.numerator}, {jc}, 0, 0, {C.txt}⟩, {D}, {"true" if i < 2 else "false"}⟩')


def ends(name, i):
    P8 = PI / 8
    if name[0] == 'Y':
        if i < 24:
            b = mp.mpf(2) ** (i // 8 - 1)
            return b * (8 + i % 8) / 8, b * (9 + i % 8) / 8
        i -= 14
        return max(mp.mpf(4), (i - mp.mpf(1) / 2) * P8), (i + mp.mpf(1) / 2) * P8
    return max(i - mp.mpf(1) / 2, 0) * P8, (i + mp.mpf(1) / 2) * P8


HEAD = '/-\nGenerated by `tools/gen/bessel/gen_bessel_j64.py`; do not edit.\n\n%s\n-/\n\n'
OPT = 'set_option maxRecDepth 100000\nset_option exponentiation.threshold 3000\n\n'
NJ, NY, NP = 113, 127, 128


def job(t):
    """A row of a table."""
    name, i = t
    if name == 'P':
        return solveP(i)
    if name[0] == 'J' and i < 2:
        return solveS(name, i)
    lo, hi = ends(name, i)
    if i >= (24 if name[0] == 'Y' else 0):
        lo, hi = (lo if lo == 4 else lo - SL), hi + SL
    return solve(name, lo, hi)[:2]


def table(name, ws, doc):
    return (f'/-- {doc} -/\ndef {name} : List (BitVec 64) :=\n  [' + ',\n   '.join(g.wrap(['0x%016x#64' % w for w in r]) for r in ws) +
            f'] ++ List.replicate {2048 - 16 * len(ws)} 0#64\n\n')


def rows64():
    """The tables and the certificates of the rows."""
    from multiprocessing import Pool
    jobs = [(m, i) for m, n in (('J0', NJ), ('J1', NJ), ('Y0', NY), ('Y1', NY), ('P', NP)) for i in range(n)]
    with Pool(8) as pool:
        out = dict(zip(jobs, pool.map(job, jobs, chunksize=4)))
    t = HEAD % ('The rows of the binary64 `j0`, `j1`, `y0`, `y1` below 44: 16 words each, the center `c`, the pairs `F(c)`, `F\'(c)` and\n'
                'the coefficients of `z^2, …, z^12`.')
    t += 'import Mathri.Special.BesselJ.F64.Rows\n\nnamespace Mathri.Special.BesselJ.F64.Data\n\nset_option maxRecDepth 100000\n\n'
    for m, n in (('J0', NJ), ('J1', NJ), ('Y0', NY), ('Y1', NY)):
        t += table(m + 'T', [out[m, i][0] for i in range(n)], f'The rows of `{m[0]}_{m[1]}` and zeros up to 2048 words.')
    g.write('F64/Data.lean', t + 'end Mathri.Special.BesselJ.F64.Data\n')
    t = HEAD % 'The rows of the binary64 `jincpi` below 255/16: `J_1(πa)` about 128 centers, 16 words each.'
    t += 'import Mathri.Special.Jincpi.F64.Row\n\nnamespace Mathri.Special.Jincpi.F64.Data\n\nset_option maxRecDepth 100000\n\n'
    t += table('T', [out['P', i][0] for i in range(NP)], 'The rows of `J_1(πa)` and zeros up to 2048 words.')
    g.write('../Jincpi/F64/Data.lean', t + 'end Mathri.Special.Jincpi.F64.Data\n')
    step = 32
    for m, n in (('J0', NJ), ('J1', NJ), ('Y0', NY), ('Y1', NY), ('P', NP)):
        o = 'true' if m[1:] == '1' else 'false'
        ns = 'Mathri.Special.Jincpi.F64' if m == 'P' else 'Mathri.Special.BesselJ.F64'
        path = '../Jincpi/F64/Cert/Row' if m == 'P' else 'F64/Cert/Row' + m
        mod = ns + '.Cert.Row' + ('' if m == 'P' else m)
        T = 'Data.T' if m == 'P' else f'Data.{m}T'
        fn = {'J': f'chkJ {K} {NS} {o} {T}', 'Y': f'chkY {K} {NS} {NL} ⟨{T2[0]}, {T2[1]}⟩ {o} {T}', 'P': f'chkP {K} {NS} {T}'}[m[0]]
        parts = []
        for k in range(0, n, step):
            who = 'jincpi' if m == 'P' else m.lower()
            t = HEAD % f'The rows from {k} on of the binary64 `{who}`.'
            t += f'import {ns}.Data\n' + ('import Mathri.Special.Jincpi.F64.Row\n' if m == 'P' else 'import Mathri.Special.BesselJ.F64.Rows\n')
            t += f'\nnamespace {mod}{k // step}\n\n{OPT}'
            for i in range(k, min(k + step, n)):
                cell = out[m, i][1]
                if m[0] in 'JP' and i == 0:
                    ck = f'chkP0 {K} {NS} {T}' if m == 'P' else f'chk0 {K} {m[1]} {T}'
                elif m[0] == 'J' and i == 1:
                    ck = f'chkS {K} {m[1]} {T} 1 (bJ 1)'
                else:
                    ck = f'{fn} {i}'
                t += f'theorem r{i} : {ck}\n    {cell} = true := by decide +kernel\n\n'
            g.write(f'{path}{k // step}.lean', t + f'end {mod}{k // step}\n')
            parts.append(f'{mod}{k // step}')
        # all rows
        ok = 'fun i h0 h1 => by\n  interval_cases i\n'
        for i in range(0 if m[0] == 'Y' else 1, n):
            lem = {'J': 'chkS_ok' if i == 1 else 'chkJ_ok', 'Y': 'chkY_ok', 'P': 'chkP_ok'}[m[0]]
            if lem in ('chkJ_ok', 'chkY_ok'):
                lem += f' (o := {o})'
            ok += f'  · exact {lem} Row{"" if m == "P" else m}{i // step}.r{i}\n'
        t = HEAD % f'The rows of the binary64 `{"jincpi" if m == "P" else m.lower()}`.'
        t += ''.join(f'import {p}\n' for p in parts) + f'\nnamespace {mod}\n\n'
        if m[0] == 'P':
            t += (f'theorem ok : ∀ i, 1 ≤ i → i < {n} → ∀ {{a : FloatLib.Floats.Binary64}}, Mathri.F64.Fin64 a → ((bP i).1 : ℝ) ≤ Mathri.F64.val a →\n'
                  f'    Mathri.F64.val a ≤ (bP i).2 → RowP {T} i a := ' + ok)
        else:
            fr, b = ('yR', 'bY') if m[0] == 'Y' else ('jR', 'bJ')
            t += f'theorem ok : ∀ i, {0 if m[0] == "Y" else 1} ≤ i → i < {n} → RowOK ({fr} {m[1]}) {T} i ({b} i) := ' + ok
        g.write(f'{path}.lean', t + f'\nend {mod}\n')


if __name__ == '__main__' and sys.argv[1] == 'try':
    t = ''
    for a in sys.argv[3:]:
        name, i = a[:2], int(a[2:])
        ws, cell, zero, C = solve(name, *ends(name, i))
        print(a, 'zero' if zero else 'reg', C.k, C.v, len(cell), flush=True)
        F = f'cenJ {K} {NS} C.j C.a' if name[0] == 'J' else f'cenY {K} {NS} {NL} C.a.log2 C.j C.a (gB {K}) ⟨{T2[0]}, {T2[1]}⟩'
        o = 'true' if name[1] == '1' else 'false'
        t += (f'theorem {a} : (fun C : Cell => cellChk {K} {o} ({F}) [{", ".join("0x%x" % w for w in ws[1:])}] C)\n  {cell} = true := by decide +kernel\n\n')
    open(sys.argv[2], 'w', encoding='utf-8', newline='\n').write(
        'import Mathri.Special.BesselJ.F64.Tab\nimport Mathri.Special.BesselJ.Center\nimport Mathri.Special.BesselJ.F32.Facts\n'
        'set_option maxRecDepth 100000\nset_option profiler true\nset_option profiler.threshold 50\nset_option Elab.async false\nset_option exponentiation.threshold 3000\n'
        'namespace Mathri.Special.BesselJ.F64\nopen Mathri.Special.BesselJ.F32\n\n' + t + 'end Mathri.Special.BesselJ.F64\n')

if __name__ == '__main__' and sys.argv[1] == 'rows':
    rows64()


# the far form: a = 44 on (15.9375 on for jincpi) with Y = 2^s/a

def series(nu, N):
    """The coefficients of the phase (y, y^3, ...) and of the modulus (1, y^2, ...) for y = 1/x, by the Hankel expansion."""
    mu = 4 * nu * nu
    a = [Q(1)]
    for k in range(1, 2 * N + 2):
        a.append(a[-1] * (mu - (2 * k - 1) ** 2) / (8 * k))
    p = [(-1) ** k * a[2 * k] for k in range(N + 1)]
    q = [(-1) ** k * a[2 * k + 1] for k in range(N + 1)]
    m2 = [sum(p[i] * p[k - i] for i in range(k + 1)) + sum(q[i] * q[k - 1 - i] for i in range(k)) for k in range(N + 1)]
    inv = [Q(1)]
    for k in range(1, N + 1):
        inv.append(-sum(m2[i] * inv[k - i] for i in range(1, k + 1)))
    b = [Q(1)]
    for k in range(1, N + 1):
        b.append((m2[k] - sum(b[i] * b[k - i] for i in range(1, k))) / 2)
    return [-inv[k] / (2 * k - 1) for k in range(1, N + 1)], b


def cheb(co, T, n):
    """The polynomial with `n` terms through `sum co_k t^k` at the Chebyshev nodes of [0, T]."""
    ts = [T / 2 * (1 + mp.cos(PI * (2 * i + 1) / (2 * n))) for i in range(n)]
    c = [mp.polyval(co[::-1], t) for t in ts]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            c[i] = (c[i] - c[i - 1]) / (ts[i] - ts[i - j])
    p = [mp.mpf(0)]
    for i in range(n - 1, -1, -1):
        q = [mp.mpf(0)] + p
        for t in range(len(p)):
            q[t] -= ts[i] * p[t]
        q[0] += c[i]
        p = q
    return p[:n]


def far64():
    t = HEAD % ("The constants of the binary64 Bessel functions of large arguments `a`, in `Y = 32/a` (`8/a` for `jincpi`): the phase\n"
                "`Y·(c0 + cl) + Y³·Q(Y²)` and the modulus `1 + Y²·B(Y²)`.")
    t += 'import Mathri.Special.BesselJ.F64.FarPhF\n\nnamespace Mathri.Special.BesselJ.F64.FarData\n\nopen Mathri.F64 Mathri.Poly Mathri.Special.RiemannZeta FloatLib.Floats\n\n' + OPT
    mq = lambda q: mp.mpf(q.numerator) / q.denominator
    for nm, nu, s, X, d in (('0', 0, 5, mp.mpf(44), mp.mpf(1)), ('1', 1, 5, mp.mpf(44), mp.mpf(1)), ('J', 1, 3, mp.mpf(14), 1 / PI)):
        ph, b = series(nu, 25)
        c0, cl = pair(mq(ph[0]) * d * mp.mpf(2) ** -s)
        # the fit in 1/a^2, the powers of two exact after
        sc = lambda ps, e: [w64(mp.ldexp(mp.mpf(float(p)), -s * (2 * i + e))) for i, p in enumerate(ps)]
        ws = sc(cheb([mq(c) * d ** (2 * i + 3) for i, c in enumerate(ph[1:])], 1 / X ** 2, 7), 3)
        bs = sc(cheb([mq(c) * d ** (2 * i + 2) for i, c in enumerate(b[1:])], 1 / X ** 2, 6), 2)
        ints = []
        for w in (ws, bs):
            K = max((fq(v).denominator.bit_length() - 1 for v in w))
            ints.append((K, [int(fq(v) * 2 ** K) for v in w]))
        who = {'0': '`j0` and `y0`', '1': '`j1` and `y1`', 'J': '`jincpi`'}[nm]
        ls = lambda v: '[' + ', '.join(v) + ']'
        t += f'/-! ## {who} -/\n\ndef c0{nm} : ℕ := 0x{c0:016x}\ndef cl{nm} : ℕ := 0x{cl:016x}\n'
        t += f'/-- `Q`. -/\ndef ph{nm} : List ℕ :=\n  {ls("0x%016x" % v for v in ws)}\n/-- `B`. -/\ndef bt{nm} : List ℕ :=\n  {ls("0x%016x" % v for v in bs)}\n'
        for v, (K, P) in (('ph', ints[0]), ('bt', ints[1])):
            t += f'def {v}{nm}Z : List ℤ :=\n  {ls(map(str, P))}\ntheorem {v}{nm}_ok : wordsOK {K} {v}{nm} {v}{nm}Z = true := by decide +kernel\n'
        q0, q1 = fq(c0), fq(cl)
        K, P = ints[0]
        A = 96400 if nm == 'J' else 180400
        assert sum(map(abs, P)) * A <= 2 ** K and (q0 * 2 ** 120).denominator == 1
        r = lambda q: f'({q.numerator} / {q.denominator} : ℚ)'
        t += f"""
/-- `c0`, `cl`, `Q` for `phF_spec`. -/
theorem phOK{nm} : PhOK {'true' if nm == 'J' else 'false'} (ExecFloat.Binary.ofNatBits c0{nm}) (ExecFloat.Binary.ofNatBits cl{nm}) ph{nm} := by
  obtain ⟨f0, v0⟩ := of_decodes (w := c0{nm}) (q := {r(q0)}) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := cl{nm}) (q := {r(q1)}) (by decide +kernel)
  obtain ⟨g, -, l⟩ := wordsOK_spec ph{nm}_ok
  have h : l1 ph{nm}Z * {A} ≤ 2 ^ {K} := by decide +kernel
  refine ⟨f0, f1, ?_, ?_, ⟨{int(q0 * 2 ** 120)}, ?_⟩, ?_, by decide, g, ?_⟩
  · rw [v0]; norm_num
  · rw [v0]; norm_num
  · rw [v0]; norm_num
  · rw [v1]; norm_num
  · have h' : (l1 ph{nm}Z : ℝ) * {A} ≤ 2 ^ {K} := by exact_mod_cast h
    have p : (0 : ℝ) < 2 ^ {K} := by positivity
    {'rw [ite_eq_left rfl]' if nm == 'J' else 'rw [ite_eq_right Bool.false_ne_true]'}
    rw [le_div_iff₀ (by norm_num)]
    refine le_of_mul_le_mul_left ?_ p
    rw [← mul_assoc, l, mul_one]; exact h'

"""
    g.write('F64/FarData.lean', t + 'end Mathri.Special.BesselJ.F64.FarData\n')


def scale(l):
    d = max(v.denominator.bit_length() - 1 for v in l)
    return d, [int(v * 2 ** d) for v in l]


def asyD(n, S, N, D, Db, nu, p, b, s, h, q):
    """The least `Ef Ev Eu f E1 E2` of `asyD` of Mathri/Special/BesselJ/Asym64.lean."""
    F11, M, w = 39916800, 2 ** D, 2 * h * h
    sup = lambda a: g.supE(2 * s, w, w, a[:n]) + g.ab(2 * q, a[n:]) // 2 ** (n * 2 * q) + 1
    P, R = g.ser(S, nu, 0, N), g.ser(S, nu, 1, N)
    P2, R2, F2 = P[::2], R[1::2], [0] + g.mul(p, p)
    sn = smul(-1, F2)
    for c in (110 * M ** 2, -7920 * M ** 4, 332640 * M ** 6, -6652800 * M ** 8):
        sn = g.mul(F2, add([c], sn))
    sn = g.mul(p, add([F11 * M ** 10], sn))
    cs = smul(-11, F2)
    for c in (990 * M ** 2, -55440 * M ** 4, 1663200 * M ** 6, -19958400 * M ** 8):
        cs = g.mul(F2, add([c], cs))
    cs = add([F11 * M ** 10], cs)
    Y, aq, den = Q(2 * h, 2 ** s), Q(g.ab(q, R), 2 ** S), F11 * 2 ** (11 * D + S)
    Ef, Ev = sup(p), sup(add(g.mul(P2, sn), smul(M, g.mul(R2, cs))))
    Eu = sup(add(smul(M, g.mul(P2, cs)), add(smul(-1, [0] + g.mul(R2, sn)), smul(-F11 * 2 ** (11 * D + S - Db), b))))
    f = Q(math.ceil(Ef * Y / M * 2 ** 40), 2 ** 40)
    ru = lambda v: Q(math.ceil(v * 2 ** 160), 2 ** 160)
    return Ef, Ev, Eu, f, ru(Q(Eu, den) + 2 * f ** 12 / 479001600 + aq * f ** 13 / 6227020800), \
        ru(Ev * Y / den + 2 * f ** 13 / 6227020800 + aq * f ** 12 / 479001600 + g.eQ(nu, N) * Y ** N)


def asyF():
    """The certificates of the fast phase and amplitude, for `x ≥ 44`, from the words of FarData.lean."""
    src = open(os.path.join(g.ROOT, 'F64/FarData.lean'), encoding='utf-8').read()
    ws = lambda nm: [int(v, 16) for v in re.search(r'def %s : List ℕ :=\n  \[([^\]]*)\]' % nm, src).group(1).split(',')]
    w1 = lambda nm: int(re.search(r'def %s : ℕ := (0x[0-9a-f]+)' % nm, src).group(1), 16)
    t = HEAD % ('The asymptotic form with the constants of `FarData`, for `x ≥ 44`: the phase `p/2^D` and the amplitude `b/2^Db` in `1/x`.')
    t += 'import Mathri.Special.BesselJ.Asym64\n\nnamespace Mathri.Special.BesselJ.F64.Cert.AsyF\n\nopen Mathri.Special.BesselJ\n\n' + OPT
    n, N, S, s, q = 12, 24, 104, 60, 5
    h = -(-2 ** (s - 1) // 44)
    for nu in (0, 1):
        D, p = scale([32 * (fq(w1('c0%d' % nu)) + fq(w1('cl%d' % nu)))] + [fq(w) * 32 ** (2 * i + 3) for i, w in enumerate(ws('ph%d' % nu))])
        Db, b = scale([Q(1)] + [fq(w) * 32 ** (2 * i + 2) for i, w in enumerate(ws('bt%d' % nu))])
        Ef, Ev, Eu, f, E1, E2 = asyD(n, S, N, D, Db, nu, p, b, s, h, q)
        assert E1 <= Q(1, 2 ** 69) and E2 <= Q(1, 2 ** 73)
        t += f'/-! ## `J_{nu}`, `Y_{nu}` -/\n\ndef p{nu} : List ℤ :=\n  {p}\ndef b{nu} : List ℤ :=\n  {b}\n\n'
        t += f'theorem ok{nu} : asyD {n} {S} {N} {D} {Db} {nu} p{nu} b{nu} {s} {h} {q} {Ef} {Ev} {Eu} ({f}) (1 / 2 ^ 69) (1 / 2 ^ 73) = true := by decide +kernel\n\n'
    g.write('F64/Cert/AsyF.lean', t + 'end Mathri.Special.BesselJ.F64.Cert.AsyF\n')


def cold64():
    """The phase of the cold path as pairs, and its certificates: for `x ≥ 44` and, closer, for `x ≥ 1024`."""
    t = HEAD % ("The phase of the cold path of the binary64 Bessel functions, in `Y = 32/a` (`8/a` for `jincpi`): `Y·C(Y²)`, with the\n"
                "coefficients of `C` as pairs.")
    t += 'import Mathri.Special.BesselJ.F64.FarPhF\n\nnamespace Mathri.Special.BesselJ.F64.ColdData\n\nopen Mathri.Special.RiemannZeta\n\n' + OPT
    a = HEAD % 'The asymptotic form with the phase of `ColdData` and the amplitude of `FarData`: `p/2^D` and `b/2^Db` in `1/x`.'
    a += 'import Mathri.Special.BesselJ.Asym64\n\nnamespace Mathri.Special.BesselJ.F64.Cert.AsyC\n\nopen Mathri.Special.BesselJ\n\n' + OPT
    src = open(os.path.join(g.ROOT, 'F64/FarData.lean'), encoding='utf-8').read()
    mq = lambda q: mp.mpf(q.numerator) / q.denominator
    ls = lambda v: '[' + ', '.join(v) + ']'
    for nm, nu, s, X, d in (('0', 0, 5, mp.mpf(44), mp.mpf(1)), ('1', 1, 5, mp.mpf(44), mp.mpf(1)), ('J', 1, 3, mp.mpf(14), 1 / PI)):
        ph = [mq(c) * d ** (2 * i + 1) for i, c in enumerate(series(nu, 34)[0])]
        ws = [pair(mp.ldexp(v, -s * (2 * i + 1))) for i, v in enumerate([ph[0]] + cheb(ph[1:30], 1 / X ** 2, 13))]
        who = {'0': '`j0` and `y0`', '1': '`j1` and `y1`', 'J': '`jincpi`'}[nm]
        t += f'/-! ## {who} -/\n\ndef c{nm} : List (ℕ × ℕ) :=\n  {ls("(0x%016x, 0x%016x)" % tuple(w) for w in ws)}\n'
        for h, j in (('h', 0), ('l', 1)):
            K = max(fq(w[j]).denominator.bit_length() - 1 for w in ws)
            t += f'def {h}{nm}Z : List ℤ :=\n  {ls(str(int(fq(w[j]) * 2 ** K)) for w in ws)}\n'
            t += f'theorem {h}{nm}_ok : wordsOK {K} (c{nm}.map Prod.{"snd" if j else "fst"}) {h}{nm}Z = true := by decide +kernel\n'
        t += '\n'
        if nm == 'J':
            continue
        bt = [int(v, 16) for v in re.search(r'def bt%s : List ℕ :=\n  \[([^\]]*)\]' % nm, src).group(1).split(',')]
        D, p = scale([(fq(w[0]) + fq(w[1])) * 32 ** (2 * i + 1) for i, w in enumerate(ws)])
        Db, b = scale([Q(1)] + [fq(w) * 32 ** (2 * i + 2) for i, w in enumerate(bt)])
        a += f'/-! ## `J_{nm}`, `Y_{nm}` -/\n\ndef p{nm} : List ℤ :=\n  {p}\ndef b{nm} : List ℤ :=\n  {b}\n\n'
        for part, n, N, lo, q, e2 in (('a', 32, 60, 44, 5, 115), ('c', 12, 16, 1024, 10, 131)):
            S, sh = 4 * N + 8, 60
            h = -(-2 ** (sh - 1) // lo)
            Ef, Ev, Eu, f, E1, E2 = asyD(n, S, N, D, Db, nu, p, b, sh, h, q)
            assert E1 <= Q(1, 2 ** 69) and E2 <= Q(1, 2 ** e2), (nm, part, float(E1), float(E2))
            a += f'theorem ok{nm}{part} : asyD {n} {S} {N} {D} {Db} {nu} p{nm} b{nm} {sh} {h} {q} {Ef} {Ev} {Eu} ({f}) (1 / 2 ^ 69) (1 / 2 ^ {e2}) = true := by decide +kernel\n\n'
    g.write('F64/ColdData.lean', t + 'end Mathri.Special.BesselJ.F64.ColdData\n')
    g.write('F64/Cert/AsyC.lean', a + 'end Mathri.Special.BesselJ.F64.Cert.AsyC\n')


def jinc64():
    """The asymptotic form with the phase and the amplitude of `jincpi`, taken to `1/x`, `x = πa`, and the phase in turns, in `1/a`:
    Jincpi/F64/Cert/Asy.lean. Every coefficient is next to the one with the powers of `π` (`cmpP`)."""
    num = lambda f, v: [int(x) for x in re.search(r'def %s : List ℤ :=\n  \[([^\]]*)\]' % v, f).group(1).split(',')]
    exp = lambda f, v: int(re.search(r'theorem %s : wordsOK (\d+)' % v, f).group(1))
    fa = open(os.path.join(g.ROOT, 'F64/FarData.lean'), encoding='utf-8').read()
    co = open(os.path.join(g.ROOT, 'F64/ColdData.lean'), encoding='utf-8').read()
    w1 = lambda v: fq(int(re.search(r'def %s : ℕ := (0x[0-9a-f]+)' % v, fa).group(1), 16))
    mp.mp.prec = 700
    KQ, KB, Kh, Kl = exp(fa, 'phJ_ok'), exp(fa, 'btJ_ok'), exp(co, 'hJ_ok'), exp(co, 'lJ_ok')
    KF = max(KQ, *((w1(v)).denominator.bit_length() - 1 for v in ('c0J', 'clJ')))
    qF = [int((w1('c0J') + w1('clJ')) * 2 ** KF)] + [v << (KF - KQ) for v in num(fa, 'phJZ')]
    qB = [1 << KB] + num(fa, 'btJZ')
    qC = [(h << (Kl - Kh)) + l for h, l in zip(num(co, 'hJZ'), num(co, 'lJZ'))]
    N, u = 256, 8 * mp.pi
    pF = [int(mp.nint(c * u ** (2 * i + 1))) for i, c in enumerate(qF)]
    bF = [int(mp.nint(c * u ** (2 * i))) for i, c in enumerate(qB)]
    pC = [int(mp.nint(c * u ** (2 * i + 1))) for i, c in enumerate(qC)]
    pT = [int(mp.nint(c * mp.mpf(8) ** (2 * i + 1) / mp.pi)) for i, c in enumerate(qC)]
    iv = lambda x: (int(mp.floor(x * mp.mpf(2) ** N)), int(mp.floor(x * mp.mpf(2) ** N)) + 1)
    E = (1 << (N - 1)) + (1 << (N - 8))
    t = HEAD % ("The asymptotic form of `J_1(πa)` with the phase and the amplitude of `jincpi`: the polynomials in `8/a` (`q…`), next to them those\n"
                "in `1/x`, `x = πa` (`p…`, `bF`), with the certificates of these, and the phase over `π` in `1/a` (`pT`).")
    t += 'import Mathri.Special.BesselJ.Asym64\nimport Mathri.Special.Jincpi.F64.PiCmp\n\nnamespace Mathri.Special.Jincpi.F64.Cert.Asy\n\nopen Mathri.Special.BesselJ\n\n' + OPT
    for v, l, doc in (('qF', qF, 'the phase, over `2^%d`' % KF), ('pF', pF, 'over `2^%d`' % KF), ('qB', qB, 'the amplitude, over `2^%d`' % KB), ('bF', bF, 'over `2^%d`' % KB),
                      ('qC', qC, 'the phase of the cold path, over `2^%d`' % Kl), ('pC', pC, 'over `2^%d`' % Kl), ('pT', pT, 'in turns, over `2^%d`' % Kl)):
        t += '/-- %s. -/\ndef %s : List ℤ :=\n  %s\n' % (doc[0].upper() + doc[1:], v, l)
    w, r = iv(u * u), 'cmpP %d %d %d %d %s %d %d %s = true := by decide +kernel\n'
    t += '\ntheorem cF : ' + r % (N, *w, E, 'qF', *iv(u), 'pF')
    t += 'theorem cB : ' + r % (N, *w, E, 'qB', 1 << N, 1 << N, 'bF')
    t += 'theorem cC : ' + r % (N, *w, E, 'qC', *iv(u), 'pC')
    t += 'theorem cT : ' + r % (N, 64 << N, 64 << N, E, 'qC', *iv(8 / mp.pi), 'pT')
    t += '\n'
    for nm, n, NN, D, p, lo, q, e2 in (('F', 12, 24, KF, pF, 50, 5, 72), ('C', 32, 60, Kl, pC, 50, 5, 116)):
        S, sh = max(4 * NN + 8, KB), 60  # `asyD` wants `Db ≤ S`
        h = -(-2 ** (sh - 1) // lo)
        Ef, Ev, Eu, f, E1, E2 = asyD(n, S, NN, D, KB, 1, p, bF, sh, h, q)
        print('jincpi', nm, 'E1 2^%.2f E2 2^%.2f' % (math.log2(E1), math.log2(E2)))
        assert E1 <= Q(1, 2 ** 67) and E2 <= Q(1, 2 ** e2)
        t += f'theorem ok{nm} : asyD {n} {S} {NN} {D} {KB} 1 {"pF" if nm == "F" else "pC"} bF {sh} {h} {q} {Ef} {Ev} {Eu} ({f}) (1 / 2 ^ 67) (1 / 2 ^ {e2}) = true := by decide +kernel\n'
    g.write('../Jincpi/F64/Cert/Asy.lean', t + '\nend Mathri.Special.Jincpi.F64.Cert.Asy\n')


if __name__ == '__main__' and sys.argv[1] == 'far':
    far64()
    asyF()
    cold64()
    jinc64()
