#!/usr/bin/env python3
"""The tables, the kernels and the data of the checks of the binary64 `fresnel_s` and `fresnel_c` (docs/fresnel.md):
writes Mathri/Special/Fresnel/F64/{Data,Ops,Cert,Cert/*}.lean.

A row of 13 words serves the x with the same nearest multiple j/8 of v = 2x (x < 1) or x^2 + 1, 8 <= j <= 284:
c1h, c1l, k0, ..., k7, h0, h1 for the kernel of tools/gen/common/erfrow.py, and the center c.
usage: .venv-win/Scripts/python.exe -X utf8 tools/gen/erf/gen_fresnel64.py [rows] [ops] [anchor]
"""
import os
import sys
from fractions import Fraction as Q

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import erfrow as er  # noqa: E402
from cellfit import _lawson, fit, word  # noqa: E402
from erfcell import cheb, dq, put  # noqa: E402
from slgen import U, Kernel, av  # noqa: E402

mp.mp.prec = 500
DIR = 'Mathri/Special/Fresnel/F64'
NS = 'Mathri.Special.Fresnel.F64'
CFG = (2 ** 256, 0)
HP = mp.pi / 2
X0 = Q(47, 8)          # from here on the auxiliary functions
J0, J1 = 8, 284        # the rows
PI100 = 3982441812995697363688351113952   # Mathri.Special.Fresnel.F64.piZ
PER = 8


def mq(x):
    return mp.mpf(x.numerator) / x.denominator


def lg(x):
    return '2^%.2f' % float(mp.log(x, 2)) if x else '0'


def ue(v):
    return lg(mq(Q(max(v.b[2], 1), U)))


# ---- the functions

def ser_s(w):
    """S(x)/x^3, w = x^4, less 1/2."""
    return sum((-1) ** n * HP ** (2 * n + 1) * w ** n / (mp.factorial(2 * n + 1) * (4 * n + 3)) for n in range(30)) - mp.mpf(1) / 2


def ser_c(w):
    """(1 - C(x)/x)/w, w = x^4."""
    return sum(-(-1) ** n * HP ** (2 * n) * w ** (n - 1) / (mp.factorial(2 * n) * (4 * n + 1)) for n in range(1, 30))


def aux(v):
    """x*f(x), x^3*g(x), v = x^-4: S = 1/2 - f*cos - g*sin, C = 1/2 + f*sin - g*cos."""
    x = v ** (-mp.mpf(1) / 4)
    if x > 40:
        return tuple(sum((-1) ** n * o * v ** n for n, o in enumerate(t)) for t in asy(12))
    a, b = mp.mpf(1) / 2 - mp.fresnels(x), mp.mpf(1) / 2 - mp.fresnelc(x)
    s, c = mp.sin(HP * x * x), mp.cos(HP * x * x)
    return x * (a * c - b * s), x ** 3 * (a * s + b * c)


def asy(n):
    f, g, o = [], [], 1
    for k in range(n):
        f.append(o / mp.pi ** (2 * k + 1))
        g.append((4 * k + 1) * o / mp.pi ** (2 * k + 2))
        o *= (4 * k + 1) * (4 * k + 3)
    return f, g


def rfit(f, r, n, scale):
    """Coefficients (words) on [0, r], each rounded before the next."""
    m = 4 * n
    xs = [r * (1 + mp.cos(mp.pi * (2 * k + 1) / (2 * m))) / 2 for k in range(m)]
    ys, sc, out = [f(x) for x in xs], [scale(x) for x in xs], []
    for i in range(n):
        c = _lawson(xs, ys, sc, list(range(i, n)), 10 if i < 3 else 2)[1]
        v = float(c[0])
        out.append(word(v))
        ys = [y - mp.mpf(v) * x ** i for x, y in zip(xs, ys)]
    return out, max(abs(y) / s for y, s in zip(ys, sc))


# ---- the kernels

def small_s(fma, ws, a=None):
    """(q, t), on [a]: S(a) = q/2 + t, q = RN(RN(a^2)*a); t = (e2 + e*a)/2 + q*P(a^4)."""
    K = Kernel({'a': a or (U, U, 0, 1, 93)}, fma, (U // 2, 40))
    a = K.v['a']
    p, e = K.prod('p', 'pe', a, a)
    q, e2 = K.prod('q', 'qe', p, a)
    w = K.mul('w', p, p)
    P = K.poly('s', w, ws, {})
    h = K.mul('h', K.ma('e', e, a, e2), K.c(word(.5)))
    return K, [q, K.ma('t', q, P, h)]


def tiny_s(fma, ws):
    """(q, t), on [a], 1 <= a <= 2: pi/6*a^3 = q/2 + t."""
    K = Kernel({'a': av(2, 1)}, fma)
    a = K.v['a']
    p, e = K.prod('p', 'pe', a, a)
    q, e2 = K.prod('q', 'qe', p, a)
    h = K.mul('h', K.ma('e', e, a, e2), K.c(word(.5)))
    return K, [q, K.ma('t', q, K.c(ws[0]), h)]


def small_c(fma, ws, a=None):
    """u, on [a]: C(a) = a - a*u, u = a^4*Q(a^4)."""
    K = Kernel({'a': a or (U, U, 0, 1, 1074)}, fma, (U // 2, 31))
    a = K.v['a']
    p = K.mul('p', a, a)
    w = K.mul('w', p, p)
    return K, [K.mul('u', w, K.poly('c', w, ws, {}))]


def far_a(fma, wf, wg, rm=1 / X0):
    """(G, F1, F), on [r, fh, dr], r = 1/x (of either sign), fh + dr = r/4: F = fh + F1 and G, the auxiliary functions."""
    rm = Q(rm)
    K = Kernel({'r': av(rm, 0, rm / 2 ** 53), 'fh': av(rm * Q(1001, 4000)), 'dr': av(rm / 2 ** 26, 0, rm / 2 ** 77)}, fma)
    r, fh, dr = [K.v[z] for z in ('r', 'fh', 'dr')]
    r2 = K.mul('r2', r, r)
    v = K.mul('v', r2, r2)
    pw = {}
    if fma:
        P = K.poly('p', v, wf, pw)
    else:   # one rounding less next to the constant term
        P = K.ma('p0', v, K.poly('p', v, wf[1:], pw), K.c(wf[0]))
    q = K.poly('q', v, wg, pw)
    F1 = K.ma('f1', r, P, dr)
    F = K.add('fa', fh, F1)
    G = K.mul('ga', K.mul('r3', r2, r), q)
    return K, [G, F1, F]


def far_t(fma, ws, wc, lm=Q(1, 2 ** 12)):
    """(m, sl), on [f, l], f = RN(g + l), |g| <= 1/2: cos(pi/2*(g + l)) = 1 - m, sin(pi/2*(g + l)) = 3/2*g + sl."""
    K = Kernel({'f': av(Q(1, 2) + lm, 0, Q(1, 2 ** 54)), 'l': av(lm)}, fma)
    f, l = K.v['f'], K.v['l']
    w = K.mul('w', f, f)
    pw = {}
    s, c = K.poly('s', w, ws, pw), K.poly('c', w, wc, pw)
    sl = K.ma('sl', f, s, K.mul('l1', l, K.c(word(1.5))))
    m = K.ma('mc', w, c, w)
    return K, [m, sl]


def far_s(fma, a, t, odd, rm=1 / X0, rel=0):
    """(s, z), on [h, fh, f1, fa, ga, u, ul, y], h = 1/2 or -1/2: h + F*(u + ul) + G*y, F = fh + f1."""
    G, F1, F = [x.b for x in a]
    m, sl = [x.b for x in t]
    neg = m
    one = (U, 0, 0, 0, 0)
    if odd:
        ub, ulb = av(Q(3, 4), 0, rel), sl
        yb = er.rnd(CFG, er.add_x(U, m, (U, 0, 0, 0, 0)))
    else:
        ub, ulb = one, neg
        yb = er.rnd(CFG, er.add_x(U, sl, ub_t(rel)))
    K = Kernel({'h': av(Q(1, 2), Q(1, 2), g=1), 'fh': av(Q(rm) * Q(1001, 4000), g=1074 if rel else 52), 'f1': F1, 'fa': F, 'ga': G, 'u': ub, 'ul': ulb, 'y': yb}, fma)
    v = K.v
    P = K.mul('p', v['fh'], v['u'])
    s, e = K.two('s', 'e', v['h'], P)
    z = K.ma('z1', v['f1'], v['u'], e)
    z = K.ma('z2', v['fa'], v['ul'], z)
    z = K.ma('z3', v['ga'], v['y'], z)
    return K, [s, z]


def ub_t(rel):
    return av(Q(3, 4), 0, rel)


def coefs():
    q16 = mp.mpf(1) / 16
    vm = 1 / mq(X0) ** 4
    R = {}
    R['sS'] = rfit(ser_s, q16, 6, lambda w: mp.mpf(1))
    R['sC'] = rfit(ser_c, q16, 6, lambda w: 1 / w)
    R['fF'] = rfit(lambda v: aux(v)[0] - mp.mpf(1) / 4, vm, 11, lambda v: v ** (-mp.mpf(1) / 4))
    R['fG'] = rfit(lambda v: aux(v)[1], vm, 10, lambda v: v ** (-mp.mpf(3) / 4))
    R['tS'] = rfit(lambda w: mp.sin(HP * mp.sqrt(w)) / mp.sqrt(w) - mp.mpf(3) / 2, mp.mpf(1) / 4 * (1 + mp.mpf(2) ** -10), 7, lambda w: 1 / mp.sqrt(w))
    R['tC'] = rfit(lambda w: (1 - mp.cos(HP * mp.sqrt(w))) / w - 1, mp.mpf(1) / 4 * (1 + mp.mpf(2) ** -10), 7, lambda w: 1 / w)
    for k, (w, e) in R.items():
        print(k, len(w), 'coefficients, error', lg(e))
    return {k: w for k, (w, _) in R.items()}


def budget(C):
    for fma in (True, False):
        K, (q, t) = small_s(fma, C['sS'])
        print('small S', fma, len(K.out), 'error of t', ue(t), 'a^3')
        K, (q, t) = tiny_s(fma, C['sS'])
        print('tiny S', fma, len(K.out), 'error of t', ue(t))
        K, (u,) = small_c(fma, C['sC'])
        print('small C', fma, len(K.out), 'error of u', ue(u), 'a^4')
        for rm, lm, rel in ((1 / X0, Q(1, 2 ** 12), 0), (Q(1, 2 ** 21), 0, Q(1, 2 ** 53))):
            a, t = far_a(fma, C['fF'], C['fG'], rm), far_t(fma, C['tS'], C['tC'], lm)
            print('  F', ue(a[1][2]), 'F1', ue(a[1][1]), 'G', ue(a[1][0]), 'm', ue(t[1][0]), 'sl', ue(t[1][1]))
            for odd in (False, True):
                K, (s, z) = far_s(fma, a[1], t[1], odd, rm, rel)
                print('far', fma, 'odd' if odd else 'even', len(a[0].out), len(t[0].out), len(K.out), 'error', ue(z),
                      '= %.2f * 2^-55' % float(Q(z.b[2] * 2 ** 55, U)))



HEAD = """/-
Generated by `tools/gen/erf/gen_fresnel64.py`; do not edit.

%s
-/
module

%s

@[expose] public section

namespace %s

"""


def index(K, v):
    """How many values after `v` the latest is."""
    names = []
    for x in K.out:
        names += [n.strip() for n in x.split(' := ')[0].strip('()').split(',')]
    return names[::-1].index(v.name)


def ops():
    C = coefs()
    budget(C)
    o = HEAD % ('The straight-line programs of the binary64 `fresnel_s` and `fresnel_c` (`Mathri.IR.SL`), each with FMA and without (`…N`).',
                'public import Mathri.IR.SL', NS) + 'open Mathri.IR\n\n'
    for nm, doc, f in (
            ('smallS', '`(q, t)` on `[a]`: `S(a) = q/2 + t`, `q = RN(RN(a²)·a)`, `t = (e₂ + e·a)/2 + q·P(a⁴)`.', lambda b: small_s(b, C['sS'])),
            ('tinyS', '`(q, t)` on `[a]`, `1 ≤ a ≤ 2`: `(π/6)·a³ = q/2 + t`.', lambda b: tiny_s(b, C['sS'])),
            ('smallC', '`u` on `[a]`: `C(a) = a - a·u`, `u = a⁴·Q(a⁴)`.', lambda b: small_c(b, C['sC'])),
            ('farA', '`(G, F1, F)` on `[r, fh, dr]`, `fh + dr = r/4`: `F = fh + F1 = r·(1/4 + P(r⁴))`, `G = r³·Q(r⁴)`.',
             lambda b: far_a(b, C['fF'], C['fG'])),
            ('farT', '`(m, sl)` on `[f, l]`, `f = g + l`: `cos (πf/2) = 1 - m`, `sin (πf/2) = 3/2·g + sl`.', lambda b: far_t(b, C['tS'], C['tC'])),
            ('farS', '`(s, z)` on `[h, fh, f1, fa, ga, u, ul, y]`, `h = ±1/2`: `h + F·(u + ul) + G·y`, `F = fh + f1`.',
             lambda b: far_s(b, far_a(b, C['fF'], C['fG'])[1], far_t(b, C['tS'], C['tC'])[1], True))):
        for b in (True, False):
            K, out = f(b)
            print(nm, b, len(K.out), 'operations, results at', [index(K, v) for v in out])
            o += f'/-- {doc} -/\n' if b else '/-- The same without FMA. -/\n'
            o += f'def {nm}Ops{"" if b else "N"} : List SL.Op := ' + K.text() + '\n\n'
    for nm, k in (('sSW', 'sS'), ('sCW', 'sC'), ('fFW', 'fF'), ('fGW', 'fG'), ('tSW', 'tS'), ('tCW', 'tC')):
        o += f'/-- The coefficients. -/\ndef {nm} : List ℕ := [' + ', '.join(f'0x{w:016x}' for w in C[k]) + ']\n\n'
    put(f'{DIR}/Ops.lean', o + f'end {NS}\n')


# ---- the rows

def xend(k):
    """The x with v = k/16, of 40 bits."""
    v = Q(k, 16)
    x = mq(v / 2) if v <= 2 else mp.sqrt(mq(v - 1))
    return Q(int(mp.nint(x * 2 ** 38)), 2 ** 38)


def center(j):
    """An odd multiple of 2^-16, so that its square is no integer, where a derivative is 0."""
    return Q(int(mp.nint((mq(xend(2 * j - 1)) + mq(xend(2 * j + 1))) / 2 * 2 ** 16)) | 1, 2 ** 16)


def zrange(j):
    """s, u, v, b: z is between (u - v)/2^s and (u + v)/2^s, below b/2^s: the cell with 2^-28 to spare."""
    c, s = center(j), 60
    a = (xend(2 * j - 1) - c - Q(1, 2 ** 28)) * 2 ** s // 1
    b = -((-(xend(2 * j + 1) - c + Q(1, 2 ** 28)) * 2 ** s) // 1)
    if (a + b) % 2:
        b += 1
    u, v = (a + b) // 2, (b - a) // 2
    return s, u, v, max(abs(u + v), abs(v - u))


def taylor(c, n):
    """The coefficients of sin and cos of pi/2*(c + z)^2."""
    a, b = [mp.sin(HP * c * c)], [mp.cos(HP * c * c)]
    for k in range(n):
        a.append(mp.pi * (c * b[k] + (b[k - 1] if k else 0)) / (k + 1))
        b.append(-mp.pi * (c * a[k] + (a[k - 1] if k else 0)) / (k + 1))
    return a, b


def words(j, t):
    """The row of S (t = 0) or C (t = 1)."""
    c = mq(center(j))
    s, u, v, b = zrange(j)
    f = [x / (k + 1) for k, x in enumerate(taylor(c, 30)[t])]
    r = mp.mpf(b) / 2 ** s
    k = fit(lambda z: mp.polyval(f[:0:-1], z), lambda z: mp.mpf(1), r, range(8), npts=20, it=6)
    F = (mp.fresnels, mp.fresnelc)[t](c)
    h, l = er.dd(f[0])   # l in multiples of 2^-150, for the checks
    return [h, word(float(Q(round(dq(l) * 2 ** 150), 2 ** 150)))] + [word(k[n]) for n in range(8)] + er.dd(F) + [word(float(center(j)))]


def comp(s, b, a, p):
    """`Mathri.Poly.comp`."""
    if not p:
        return []
    q = comp(s, b, a, p[1:])
    r = [b * x for x in q] + [0]
    for i, x in enumerate(q):
        r[i + 1] += a * x
    r[0] += p[0] * 2 ** (s * (len(p) - 1))
    return r


def up_q(x):
    x = Q(x)
    return -((-x.numerator) // x.denominator)


def near(x, k):
    return int(mp.nint(x * mp.mpf(2) ** k))


def ab(q, p):
    """`Mathri.Special.F64.LogRow.ab`."""
    r = 0
    for a in reversed(p):
        r = abs(a) + 1 + (r >> q)
    return r


def zq(j):
    s, _, _, b = zrange(j)
    q = 0
    while b * 2 ** (q + 1) <= 2 ** s:
        q += 1
    return q


def nterms(j):
    """The least number of terms of the Taylor polynomials for which the residuals pass."""
    c, q = center(j), zq(j)
    t, a = c.denominator.bit_length() - 1, c.numerator

    def res(sg, A, B):
        r = [2 ** (100 + t) * (k + 1) * A[k + 1] for k in range(len(A) - 1)] + [0, 0]
        for k, x in enumerate(B):
            r[k] -= sg * PI100 * a * x
            r[k + 1] -= sg * PI100 * 2 ** t * x
        return r
    for n in range(12, 24):
        A, B = [[near(x / (k + 1), 100) * (k + 1) for k, x in enumerate(f)] for f in taylor(mq(c), n - 1)]
        if max(ab(q, res(1, A, B)), ab(q, res(-1, B, A))) <= 2 ** (130 + t):
            return n
    raise ValueError(j)


def rowc(j, ws, t):
    """The text of the `RowC`."""
    c, NT = mq(center(j)), nterms(j)
    s, u, v, b = zrange(j)
    S = [near(x / (k + 1), 100) for k, x in enumerate(taylor(c, NT - 1)[t])]
    p = [dq(ws[0]) + dq(ws[1])] + [dq(w) for w in ws[2:10]]
    A = []
    for k in range(max(len(p), NT)):
        q = (p[k] if k < len(p) else 0) * 2 ** 160
        assert Q(q).denominator == 1, (j, k)
        A.append(int(q) - (2 ** 60 * S[k] if k < NT else 0))
    n = len(A) - 1
    P = [x * 2 ** (n - k) for k, x in enumerate(comp(s, u, v, A))]
    E1 = up_q(Q(sum(map(abs, cheb(0, 1, P))), 2 ** (s * n + n))) + 1
    y = near((mp.fresnels, mp.fresnelc)[t](c), 120)
    errc = abs(dq(ws[10]) + dq(ws[11]) - Q(y, 2 ** 120)) + Q(1, 2 ** 107)
    errp = Q(E1, 2 ** 160) + Q(4, 2 ** 64)
    r = Q(b, 2 ** s)
    Er, Lm = er.ker2(CFG, (b * 2 ** (256 - s), 0, 0, 0, 112), ws[:12], 0)
    E = up_q((Q(Er, 2 ** 256) + errc + r * errp) * 2 ** 100)
    lo = (abs(Q(y, 2 ** 120)) - Q(1, 2 ** 107) - er.pabs([Q(0)] + p, r) - r * errp) * 2 ** 100 // 1
    rel = float(mp.log(mq(Q(E, lo)), 2))
    assert 2 ** 54 * E <= lo, (j, t, rel)
    return f'⟨{s}, {u}, {v}, {b},\n    [{", ".join(map(str, S))}],\n    {E1}, {y}, {Er}, {Lm}, {E}, {lo}⟩', rel


def tayc(j):
    """The text of the `TayC`."""
    c = center(j)
    t = c.denominator.bit_length() - 1
    th = HP * mq(c) ** 2
    m = 20
    while th ** m / mp.factorial(m) > mp.mpf(2) ** -141:
        m += 1
    F = 140 + int(1.5 * th) + 8
    return f'⟨{t}, {c.numerator}, {zq(j)}, {F}, {m}, {near(mp.sin(th), 120)}, {near(mp.cos(th), 120)}⟩'


def anchor():
    """S, C, sin and cos at 47/8, for the auxiliary functions."""
    x = mq(X0)
    th = HP * x * x
    m = 20
    while th ** m / mp.factorial(m) > mp.mpf(2) ** -141:
        m += 1
    y = [near(f, 120) for f in (mp.fresnels(x), mp.fresnelc(x), mp.sin(th), mp.cos(th))]
    o = HEAD % ('`S`, `C`, `sin` and `cos` of `πx²/2` at `x = 47/8`, the anchor of the auxiliary functions.', 'public import Mathri.Special.Fresnel.Encl', f'{NS}.Cert')
    o += 'open Mathri.Special.Fresnel\n\n/-- `S`, `C`, `sin`, `cos`. -/\n'
    for n, v in zip(('ySa', 'yCa', 'ysa', 'yca'), y):
        o += f'def {n} : ℚ := {v} / 2 ^ 120\n'
    o += f'\ntheorem anchor_ok : frOK {140 + int(1.5 * th) + 8} {m} {X0.numerator} 3 ySa yCa ysa yca (1 / 2 ^ 118) = true := by decide +kernel\n'
    put(f'{DIR}/Cert/Anchor.lean', o + f'\nend {NS}.Cert\n')


def rows():
    T = [[words(j, t) for j in range(J0, J1 + 1)] for t in (0, 1)]
    o = HEAD % ('The tables of the binary64 `fresnel_s` (`TS`) and `fresnel_c` (`TC`): 277 rows of 13 words each, then zeros up to 4096 words.',
                'public import Mathri.IR', f'{NS}.Data')
    for nm, X in (('TS', T[0]), ('TC', T[1])):
        X = sum(X, [])
        body = ',\n    '.join(', '.join(f'0x{w:016x}#64' for w in X[i:i + 4]) for i in range(0, len(X), 4))
        o += f'set_option maxRecDepth 100000 in\ndef {nm} : List (BitVec 64) :=\n  [{body}] ++ List.replicate {4096 - len(X)} 0#64\n\n'
    put(f'{DIR}/Data.lean', o + f'end {NS}.Data\n')
    n, worst = J1 - J0 + 1, [-99, -99]
    parts = (n + PER - 1) // PER
    for g in range(parts):
        o = HEAD % (f'The checks of the rows {g * PER} to {min(n, g * PER + PER) - 1} of the tables of the binary64 Fresnel integrals.',
                    f'public import {NS}.Cells\npublic import {NS}.Data', f'{NS}.Cert.Rows{g}')
        o += f'open Mathri.Special.F64 {NS}\n\nset_option maxRecDepth 100000\n\n'
        for i in range(g * PER, min(n, g * PER + PER)):
            r = [rowc(J0 + i, T[t][i], t) for t in (0, 1)]
            worst = [max(w, x[1]) for w, x in zip(worst, r)]
            o += f'def D{i} : TayC := {tayc(J0 + i)}\n\ndef S{i} : TayRow.RowC := {r[0][0]}\n\ndef C{i} : TayRow.RowC := {r[1][0]}\n\n'
            o += f'theorem tay{i} : tayOK D{i} S{i} C{i} = true := by decide +kernel\n\n'
            o += f'theorem okS{i} : rowChk Data.TS {i} D{i} S{i} = true := by decide +kernel\n\n'
            o += f'theorem okC{i} : rowChk Data.TC {i} D{i} C{i} = true := by decide +kernel\n\n'
        put(f'{DIR}/Cert/Rows{g}.lean', o + f'end {NS}.Cert.Rows{g}\n')
    o = HEAD % ('The checks of the rows of the tables of the binary64 Fresnel integrals, together.',
                f'public import {NS}.Cells\n' + '\n'.join(f'public import {NS}.Cert.Rows{g}' for g in range(parts)), f'{NS}.Cert')
    o += f'open {NS}\n\ntheorem rows_ok : RowsOK Data.TS Data.TC := by\n  intro i hi\n  match i, hi with\n'
    for i in range(n):
        R = f'Rows{i // PER}'
        o += f'  | {i}, _ => exact ⟨{R}.D{i}, {R}.S{i}, {R}.C{i}, {R}.tay{i}, {R}.okS{i}, {R}.okC{i}⟩\n'
    o += f'  | n + {n}, h => exact absurd h (by omega)\n'
    put(f'{DIR}/Cert.lean', o + f'\nend {NS}.Cert\n')
    print(n, 'rows, worst error 2^%.2f (S), 2^%.2f (C) of the value' % tuple(worst))


def main():
    a = sys.argv[1:] or ['rows', 'ops', 'anchor']
    if 'ops' in a:
        ops()
    if 'anchor' in a:
        anchor()
    if 'rows' in a:
        rows()


if __name__ == '__main__':
    main()
