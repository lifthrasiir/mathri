#!/usr/bin/env python3
"""The tables of the binary64 `lambertw0` and `lambertwm1` (docs/lambertw0.md) and the data of their checks
(`Mathri.Special.Lambertw0.F64.RowCert`): writes Mathri/Special/Lambertw0/F64/{Data,Cert,Cert/*}.lean.

A row has 14 words: the center c, h0 = W(c), and c1, ..., c12 of h0 + v*(c1 + v*(c2 + ...)), v the argument less c.
The center is moved off the middle of the interval by some units in the last place until W(c) is nearly a double.
The argument is
  TL (W0, by the leading bits of u):   log x for x > 1/16, u = log x + 4;  x itself for -1/4 < x < -1/16, u = -x
  TM (W-1):                            -log(-x) for -0.18 < x < 0, u the argument
  TP, TQ (W0, W-1, by round(16 p)):    p = sqrt(2(e x + 1)); a 15th word is 1/(2c), 0 in the first row
usage: .venv-win/Scripts/python.exe -X utf8 tools/gen/expint/gen_lambertw64.py [--dry]
"""
import os
import sys
from fractions import Fraction as Q

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import erfrow as er  # noqa: E402
from cellfit import fit, word  # noqa: E402
from erfcell import cheb, dq  # noqa: E402
from leanmod import as_module  # noqa: E402

mp.mp.prec = 260
DIR = 'Mathri/Special/Lambertw0/F64'
NS = 'Mathri.Special.Lambertw0.F64'
CFG = (2 ** 256, 0)
E, L, X, P = 0, 1, 2, 3      # the kinds of argument (P on W-1 is 4 in Lean)
U = Q(1, 2 ** 53)
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..')


def put(path, text):
    with open(os.path.join(ROOT, path), 'w', encoding='utf8', newline='\n') as f:
        f.write(as_module(text))


def mq(x):
    return mp.mpf(x.numerator) / x.denominator


def newton(w, l, s):
    """w with log w + s w = s l."""
    for _ in range(60):
        d = (mp.log(w) + s * w - s * l) / (1 / w + s)
        w -= d
        if abs(d) < abs(w) * mp.mpf(2) ** -250:
            return w
    raise ValueError


def value(kind, br, a):
    """W on the branch br at the argument a."""
    a = mp.mpf(a)
    if kind == E:
        return newton(mp.lambertw(mp.exp(a)).real if a < 100 else a - mp.log(a), a, 1)
    if kind == L:
        return -newton(-mp.lambertw(-mp.exp(-a), -1).real if a < 100 else a + mp.log(a), a, -1)
    if kind == P:
        if a == 0:
            return mp.mpf(-1)
        if a < 0:           # the other branch, analytically
            a, br = -a, -1 - br
        a = (a * a / 2 - 1) / mp.e
    return mp.lambertw(a, br).real


def slope(kind, br, a):
    """dW/da."""
    w = value(kind, br, a)
    if kind in (E, L):
        return w / (1 + w) if kind == E else -w / (1 + w)
    if kind == X:
        return mp.exp(-w) / (1 + w)
    return mp.mpf(a) * mp.exp(-w - 1) / (1 + w)


def arg(kind, w):
    """The argument at which W = w."""
    if kind == E:
        return w + mp.log(w)
    if kind == L:
        return -w - mp.log(-w)
    if kind == X:
        return w * mp.exp(w)
    return mp.sqrt(2 * (1 + w * mp.exp(w + 1)))


def center(kind, br, m):
    """(c, h0), c near m."""
    if m == 0 and kind == P:
        return 0.0, -1.0
    h = float(value(kind, br, m))
    best = None
    for k in range(3000):
        w = h + (k // 2 + 1) * (-1) ** k * abs(h) * 2.0 ** -52
        a = arg(kind, mp.mpf(w))
        c = float(a)
        e = abs((a - mp.mpf(c)) / (a * mp.mpf(2) ** -53))
        if best is None or e < best[0]:
            best = (e, c, w)
        if e < 1 / 1024:
            break
    return best[1:]


# -- the bounds of the kernel, as Mathri.IR.SL.absRun has them

def ker(z, ws, f):
    cfg, R = CFG, CFG[0]

    def mul(a, b):
        return er.rnd(cfg, er.mul_x(a, b))

    def add(a, b):
        return er.rnd(cfg, er.add_x(R, a, b))

    def fma(a, b, c):
        return er.rnd(cfg, er.add_x(R, er.mul_x(a, b), c)) if f else add(mul(a, b), c)
    c = [None] + [er.cst(w) for w in ws]
    z2 = mul(z, z)
    z4 = mul(z2, z2)
    b0 = fma(z2, fma(z, c[5], c[4]), fma(z, c[3], c[2]))
    b1 = fma(z2, fma(z, c[9], c[8]), fma(z, c[7], c[6]))
    b2 = fma(z2, c[12], fma(z, c[11], c[10]))
    q = fma(z4, fma(z4, b2, b1), b0)
    return fma(z, c[1], mul(z2, q))


# -- polynomials

def padd(p, q):
    n = max(len(p), len(q))
    return [(p[k] if k < len(p) else 0) + (q[k] if k < len(q) else 0) for k in range(n)]


def pmul(p, q):
    o = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            o[i + j] += a * b
    return o


def sup(D, r):
    """A bound of |D| on [-r, r] by Chebyshev's basis, as Mathri.Poly.supIv has it."""
    A = [Q(a) * r ** k * 2 ** (len(D) - 1 - k) for k, a in enumerate(D)]
    return sum(map(abs, cheb(0, 1, A))) / 2 ** (len(D) - 1)


def pabs(p, r):
    return sum(abs(c) * r ** k for k, c in enumerate(p))


def cup(x, k):
    return -((-x.numerator * 2 ** k) // x.denominator)


SR = 40       # the radius r in multiples of 2^-40


class Row:
    def __init__(self, kind, br, lo, hi, mid):
        self.kind, self.br = kind, br
        c, h = center(kind, br, mid)
        self.c, self.h = Q(c), Q(h)
        self.lo, self.hi, self.mid = Q(lo), Q(hi), mid
        self.A = (max(abs(self.lo), abs(self.hi)) + Q(1, 2 ** 40)) * (1 + Q(1, 2 ** 9))
        self.s = self.A / 2 ** 11 + Q(1, 2 ** 38) if kind in (E, L) else Q(1, 2 ** 40) if kind == P else 0
        self.rn = cup(max(abs(self.hi - self.c), abs(self.c - self.lo)) + self.s, SR)
        self.r = Q(self.rn, 2 ** SR)
        r, cm = mq(self.r), mp.mpf(c)
        if mid == 0:
            r = mq(self.r)
        sl = (1.0 if br == 0 else -1.0) if kind == P and mid == 0 else None
        f = fit(lambda v: slope(kind, br, cm + v), lambda v: mp.mpf(1), r, range(12), {0: sl} if sl else None,
                npts=26, it=1)
        self.co = [sl if k == 0 and sl else float(mp.mpf(f[k]) / (k + 1)) for k in range(12)]
        self.ws = [word(c), word(h)] + [word(a) for a in self.co]
        if kind == P:
            self.ws.append(word(0.5 / c if c else 0.0))

    def ez(self):
        """The error of the reduced argument."""
        if self.kind in (E, L):
            k = 1 if self.r + self.s <= abs(self.c) / 2 else 2      # rh - c is exact near c
            return (self.r + self.s) * U * (k + Q(1, 2 ** 10)) + self.A / 2 ** 61 + Q(1, 2 ** 100)
        if self.kind == X:
            return Q(0)
        if self.c == 0:
            return 3 * U * self.r
        return 2 * U * self.r * (1 + Q(1, 2 ** 9)) + Q(5, 2) * U * self.r * (self.c + self.r) / self.c + Q(1, 2 ** 80)

    def cert(self):
        """The fields of the row's `RowCert` and the total error relatively to the value."""
        k, s, r, c = self.kind, 1 if self.kind == E else -1, self.r, self.c
        p = [s * a for a in [self.h] + [Q(x) for x in self.co]]
        if k in (E, L):
            M, N = [Q(1)], [Q(-s)]
        elif k == X:
            M, N = [-c, Q(-1)], [Q(1)]
        else:
            M, N = [1 - c ** 2 / 2, -c, Q(-1, 2)], [c, Q(1)]
        der = [a * i for i, a in enumerate(p)][1:]
        D = padd(pmul(pmul(der, M), padd([Q(1)], [s * a for a in p])), pmul(N, p))
        pl = p[0] - r * pabs(p[1:], r)
        ph = p[0] + r * pabs(p[1:], r)
        ml = M[0] - r * pabs(M[1:], r)
        assert pl > 0 and ml > 0, (k, float(c), float(pl), float(ml))
        G = max(a.denominator.bit_length() - 1 for a in D)
        Dn = cup(sup(D, r), G) + 1
        LL = Q(Dn, 2 ** G) / (pl * ml)
        ez = cup(self.ez(), 256)
        z = (self.rn * 2 ** 216, 0, ez, 0, 1074)
        Er = max(ker(z, self.ws[2:14], f)[2] for f in (True, False))
        if c == 0:
            b, eta, lw = 0, cup(8 * LL, 160), 0
            assert Q(Er, 2 ** 256) + Q(eta, 2 ** 160) <= Q(1, 2 ** 54) and eta <= 2 ** 100
        else:
            a0 = {E: lambda: -mq(c), L: lambda: mq(c), X: lambda: -mp.log(-mq(c)),
                  P: lambda: 1 - mp.log(1 - mq(c) ** 2 / 2)}[k]()
            b = int(abs(mp.log(mq(p[0])) + s * mq(p[0]) + a0) * mp.mpf(2) ** 160) + 2 ** 42      # the width of the enclosure of the logarithm
            B = Q(b, 2 ** 160) + LL * r
            err = 2 * B
            for _ in range(8):
                m = ph + err if s == 1 or ph < 1 else pl - err
                err = Q(cup(B / abs(1 / m + s) * (1 + Q(1, 2 ** 20)), 160), 2 ** 160)
            m = ph + err if s == 1 or ph < 1 else pl - err
            assert B * m <= err * abs(1 + s * m) and (s == 1 or (m < 1 if self.br == 0 else m > 1))
            eta = cup(err, 160)
            lw = 0
            while Q(2 ** (lw + 1), 2 ** 64) <= pl - err:
                lw += 1
            assert Q(2 ** lw, 2 ** 64) <= pl - err
            if Q(Er, 2 ** 256) + err > Q(2 ** lw, 2 ** 117):
                print('FAILS', k, float(c), *(float(x * 2 ** 53 * Q(2 ** 64, 2 ** lw)) for x in (Q(Er, 2 ** 256), err, LL * r, Q(ez, 2 ** 256), pl)))
        kd = 4 if k == P and self.br else k
        rel = float(mp.log(mq((Q(Er, 2 ** 256) + Q(eta, 2 ** 160)) / Q(2 ** lw, 2 ** 64) if c else
                              (Q(Er, 2 ** 256) + Q(eta, 2 ** 160)) * 2), 2))
        return f'⟨{kd}, {self.rn}, {G}, {Dn}, {b}, {eta}, {ez}, {Er}, {lw}⟩', rel


def urows(kind, br, off, n0, n1, sgn=1):
    """The rows of u = arg + off (or -arg) with word >> 49 from n0 to n1 - 1."""
    o = []
    for n in range(n0, n1):
        a, b = dq(n << 49), dq((n + 1) << 49)
        lo, hi = (a - off, b - off) if sgn > 0 else (-b, -a)
        o.append((kind, br, lo, hi, float((lo + hi) / 2)))
    return o


def top(x):
    return word(x) >> 49


# -- the series near zero

SN = 16


def series():
    """q1, ..., q16 of W(x) = x - x^2 + x^3 (q1 + q2 x + ...) and the fields of the check."""
    def d(x):       # (W/x)' / x
        w = mp.lambertw(x).real
        return (w / (1 + w) - w) / x / x

    f = fit(d, lambda v: mp.mpf(1), mp.mpf(1) / 16, range(SN + 1), {0: -1.0}, npts=2 * SN + 4, it=1)
    q = [float(mp.mpf(f[k]) / (k + 1)) for k in range(1, SN + 1)]
    b, r = [Q(1), Q(-1)] + [Q(a) for a in q], Q(1, 16)
    D = padd(pmul([a * i for i, a in enumerate(b)][1:], padd([Q(1)], [Q(0)] + b)), pmul(b, b))
    G = max(a.denominator.bit_length() - 1 for a in D)
    Dn = cup(sup(D, r), G) + 1
    assert b[0] - r * pabs(b[1:], r) >= Q(9, 10) and Q(Dn, 2 ** G) <= Q(1, 2 ** 57)
    cfg, w, Er = (2 ** 252, 60), [None] + [er.cst(word(a)) for a in q], 0
    x = (2 ** 256, 2 ** 256, 0, 1, 1074)

    def mul(a, b):
        return er.rnd(cfg, er.mul_x(a, b))

    def add(a, b):
        return er.rnd(cfg, er.add_x(cfg[0], a, b))

    for fm in (True, False):
        def fma(a, b, c):
            return er.rnd(cfg, er.add_x(cfg[0], er.mul_x(a, b), c)) if fm else add(mul(a, b), c)
        x2 = mul(x, x)
        x4, x3 = mul(x2, x2), mul(x, x2)
        e = [fma(x4, fma(x2, fma(x, w[i + 8], w[i + 7]), fma(x, w[i + 6], w[i + 5])),
                 fma(x2, fma(x, w[i + 4], w[i + 3]), fma(x, w[i + 2], w[i + 1]))) for i in (0, 8)]
        t = mul(x3, fma(mul(x4, x4), e[1], e[0]))
        l = er.rnd(cfg, er.add_x(cfg[0], er.mul_x(x, x), t)) if fm else add(t, x2)
        assert l[3] == 2
        Er = max(Er, l[2])
    assert Er <= 3 * 2 ** 203
    return [word(a) for a in q], G, Dn, Er


def urows(kind, br, off, n0, n1, sgn=1):
    """The rows of u = arg + off (or -arg) with word >> 49 from n0 to n1 - 1."""
    o = []
    for n in range(n0, n1):
        a, b = dq(n << 49), dq((n + 1) << 49)
        lo, hi = (a - off, b - off) if sgn > 0 else (-b, -a)
        o.append((kind, br, lo, hi, float((lo + hi) / 2)))
    return o


def top(x):
    return word(x) >> 49


HEAD = '''/-
Generated by `tools/gen/expint/gen_lambertw64.py`; do not edit.

%s
-/
module

%s

@[expose] public section

namespace %s

'''
CH = 8        # rows to a module


def words(name, doc, ws):
    b = ',\n    '.join(', '.join(f'0x{w:016x}#64' for w in ws[i:i + 4]) for i in range(0, len(ws), 4))
    return f'/-- {doc} -/\ndef {name} : List (BitVec 64) :=\n  [{b}]\n\n'


def main():
    X0, X1 = top(1 / 16), top(1 / 4)
    E0, E1 = top(4 - 2.7726), top(4 + 709.79) + 1
    L0, L1 = top(1.69), top(745.2) + 1

    def pr(br, n):
        return [(P, br, Q(2 * j - 1, 32), Q(2 * j + 1, 32), j / 16) for j in range(n)]
    tabs = [('T0', urows(E, 0, 4, E0, E1) + urows(X, 0, 0, X0, X1, -1) + pr(0, 14)),
            ('T1', urows(L, -1, 0, L0, L1) + pr(-1, 17))]
    print('first words >> 49:', hex(E0), hex(X0), hex(L0), 'rows:', E1 - E0, X1 - X0, 14, L1 - L0, 17)
    qs, G, Dn, Er = series()
    data, worst = '', {}
    for n, t in tabs:
        rows, ce = [], []
        for i, a in enumerate(t):
            R = Row(*a)
            c, rel = R.cert()
            ce.append(c)
            rows.append(R.ws + [0] * (16 - len(R.ws)))
            worst[(n, R.kind)] = max(worst.get((n, R.kind), -99), rel)
        ws = [w for r in rows for w in r]
        ws += [0] * (2048 - len(ws))
        data += words(n, f'The rows of `{"lambertw0" if n == "T0" else "lambertwm1"}`.', ws)
        if '--dry' in sys.argv:
            continue
        nm = (len(rows) + CH - 1) // CH
        for q in range(nm):
            js = range(CH * q, min(CH * q + CH, len(rows)))
            o = HEAD % (f'The checks of the rows {js[0]} to {js[-1]} of the table `{n}` of the binary64 `lambertw0` and '
                        '`lambertwm1`.', f'public import {NS}.Cell\npublic import {NS}.Data', f'{NS}.Cert.{n}R{q}')
            o += f'open {NS}\n\nset_option maxRecDepth 100000\n\n'
            for j in js:
                o += f'theorem ok{j} : {n}OK Data.{n} {j} {ce[j]} = true := by\n  decide +kernel\n\n'
            put(f'{DIR}/Cert/{n}R{q}.lean', o + f'end {NS}.Cert.{n}R{q}\n')
        o = HEAD % (f'The checks of the rows of the table `{n}` of the binary64 `lambertw0` and `lambertwm1`, together.',
                    '\n'.join(f'public import {NS}.Cert.{n}R{q}' for q in range(nm)), f'{NS}.Cert.{n}')
        o += f'open {NS}\n\ntheorem ok : ∀ j < {len(rows)}, ∃ C, {n}OK Data.{n} j C = true := by\n  intro j hj\n  match j, hj with\n'
        o += ''.join(f'  | {j}, _ => exact ⟨_, {n}R{j // CH}.ok{j}⟩\n' for j in range(len(rows)))
        o += f'  | _ + {len(rows)}, h => exact absurd h (by omega)\n\nend {NS}.Cert.{n}\n'
        put(f'{DIR}/Cert/{n}.lean', o)
    print('worst row, against 2^-53 of the power of two below the value:', worst)
    print('series:', float(mp.log(mq(Q(Dn, 2 ** G)), 2)), Er / 2 ** 203)
    if '--dry' in sys.argv:
        return
    qw = ', '.join(f'0x{w:016x}' for w in qs)
    put(f'{DIR}/Data.lean', HEAD % ('The tables of the binary64 `lambertw0` and `lambertwm1` (docs/lambertw0.md): rows of 16 '
                                    'words, and the\ncoefficients of the series near zero.', 'public import Mathri.IR', f'{NS}.Data') +
        'set_option maxRecDepth 100000\n\n' + data + f'/-- `q1, …, q16`. -/\ndef qs : List ℕ :=\n  [{qw}]\n\nend {NS}.Data\n')
    put(f'{DIR}/Cert/Series.lean', HEAD % ('The check of the series of the binary64 `lambertw0` near zero.',
                                           f'public import {NS}.Ser\npublic import {NS}.Data', f'{NS}.Cert.Series') +
        f'open {NS}\n\nset_option maxRecDepth 100000\n\ntheorem ok : serOK Data.qs {G} {Dn} {Er} = true := by\n'
        f'  decide +kernel\n\nend {NS}.Cert.Series\n')


main()
