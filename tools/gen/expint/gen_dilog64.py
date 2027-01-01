#!/usr/bin/env python3
"""The tables, the kernels and the data of the checks of the binary64 `dilog` (docs/dilog.md): writes
Mathri/Special/Dilog/F64/{Data,Ops,Cert,Cert/*}.lean.

A row of 13 words serves the x with |1 - x| in one of the 16 intervals of a binade of [1/8, 16), 112 rows for x < 1,
then 112 for x > 1: c1h, c1l, k0, ..., k7, h0, h1 for the kernel of tools/gen/common/erfrow.py, and the center c. The center is
the middle of the interval but for the row with the zero of the function, where it is the double next to the zero.
usage: .venv-win/Scripts/python.exe -X utf8 tools/gen/expint/gen_dilog64.py [rows] [ops] [pts] [runs]
"""
import os
import sys
from fractions import Fraction as Q

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import erfrow as er  # noqa: E402
from cellfit import _lawson, fit, word  # noqa: E402
from erfcell import cheb, dq, put  # noqa: E402
from slgen import Kernel, av  # noqa: E402

mp.mp.prec = 400
DIR = 'Mathri/Special/Dilog/F64'
NS = 'Mathri.Special.Dilog.F64'
CFG = (2 ** 256, 0)
NT = 20      # terms of the Taylor polynomials of the checks
SKIP = (46, 47, 48)   # |x| < 1/16
ZERO = 112 + 103
PER = 8


def mq(x):
    return mp.mpf(x.numerator) / x.denominator


def F(x):
    if abs(x) < 1:
        return mp.re(mp.polylog(2, x))
    if x > 1:
        return mp.pi ** 2 / 3 - mp.log(x) ** 2 / 2 - mp.polylog(2, 1 / x)
    return -mp.pi ** 2 / 6 - mp.log(-x) ** 2 / 2 - mp.polylog(2, 1 / x)


C0 = Q(float(mp.findroot(F, 12.595)))


def ylo(i):
    """The least |1 - x| of the row i < 112 of a sign."""
    return Q(16 + i % 16, 16) * Q(2) ** (i // 16 - 3)


def cell(j):
    """lo, hi: x is between them."""
    i = j % 112
    a, b = ylo(i), ylo(i + 1)
    return (1 - b, 1 - a) if j < 112 else (1 + a, 1 + b)


def center(j):
    lo, hi = cell(j)
    return C0 if j == ZERO else (lo + hi) / 2


def zrange(j):
    """s, u, v, b: z is between (u - v)/2^s and (u + v)/2^s, below b/2^s: the cell with 2^-40 to spare."""
    lo, hi = cell(j)
    c = center(j)
    s = 60
    a, b = lo - c - Q(1, 2 ** 40), hi - c + Q(1, 2 ** 40)
    a, b = a * 2 ** s // 1, -((-b * 2 ** s) // 1)
    if (a + b) % 2:
        b += 1
    u, v = (a + b) // 2, (b - a) // 2
    return s, u, v, max(abs(u + v), abs(v - u))


def series(c, n):
    """The coefficients of (F(c + z) - F(c))/z."""
    w = 1 - c
    lg = [mp.log(abs(w))] + [-1 / (k * w ** k) for k in range(1, n)]
    g = []
    for k in range(n):
        g.append((-lg[k] - (g[k - 1] if k else 0)) / c)
    return [g[k] / (k + 1) for k in range(n)]


def words(j):
    if j in SKIP:
        return [0] * 13
    c = mq(center(j))
    s, u, v, b = zrange(j)
    f = series(c, 40)

    def g(z):
        return mp.polyval(f[:0:-1], z)
    m, r = mp.mpf(u) / 2 ** s, mp.mpf(v) / 2 ** s
    if j == ZERO:
        n = 40
        xs = [m + r * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
        ks, todo = [], list(range(8))
        ys = [g(x) for x in xs]
        while todo:
            _, cf = _lawson(xs, ys, [1 / abs(x) for x in xs], todo, 12 if len(todo) > 5 else 1)
            v0 = float(cf[0])
            ks.append(v0)
            ys = [y - mp.mpf(v0) * x ** todo[0] for x, y in zip(xs, ys)]
            todo = todo[1:]
        h = [0, word(float(F(c)))]
    else:
        k = fit(g, lambda z: mp.mpf(1), r, range(8), npts=20, it=6)
        ks = [k[n] for n in range(8)]
        h = er.dd(F(c))
    return er.dd(f[0]) + [word(x) for x in ks] + h + [word(float(center(j)))]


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


def I100(x):
    return int(mp.nint(x * mp.mpf(2) ** 100))


def cert(j, ws):
    """The texts of the `RowC` and the `TayC`."""
    c = center(j)
    cm = mq(c)
    s, u, v, b = zrange(j)
    S = [I100(x) for x in series(cm, NT)]
    p = [dq(ws[0]) + dq(ws[1])] + [dq(w) for w in ws[2:10]]
    A = []
    for k in range(max(len(p), NT)):
        q = (p[k] if k < len(p) else 0) * 2 ** 160
        assert Q(q).denominator == 1, (j, k)
        A.append(int(q) - (2 ** 60 * S[k] if k < NT else 0))
    n = len(A) - 1
    P = [x * 2 ** (n - k) for k, x in enumerate(comp(s, u, v, A))]
    E1 = up_q(Q(sum(map(abs, cheb(0, 1, P))), 2 ** (s * n + n))) + 1
    y = int(mp.nint(F(cm) * mp.mpf(2) ** 120))
    errc = abs(dq(ws[10]) + dq(ws[11]) - Q(y, 2 ** 120)) + Q(1, 2 ** 107)
    errp = Q(E1, 2 ** 160) + Q(4, 2 ** 64)
    r = Q(b, 2 ** s)
    Er, Lm = er.ker2(CFG, (b * 2 ** (256 - s), 0, 0, 0, 112), ws[:12], 0) if j != ZERO else (0, 0)
    E = up_q((Q(Er, 2 ** 256) + errc + r * errp) * 2 ** 100)
    lo = (abs(Q(y, 2 ** 120)) - Q(1, 2 ** 107) - er.pabs([Q(0)] + p, r) - r * errp) * 2 ** 100 // 1
    if j == ZERO:
        E = lo = 0
    assert j == ZERO or 2 ** 54 * E <= lo, (j, E, lo, float(mp.log(mq(Q(E, max(lo, 1))), 2)))
    pos = c > 1
    a = abs(1 - c)
    t = (a.denominator).bit_length() - 1
    q = 0
    while b * 2 ** (q + 1) <= 2 ** s:
        q += 1
    L = [int(mp.nint((-1) ** k * mp.mpf(2) ** 100 / ((k + 1) * mq(a) ** (k + 1)))) for k in range(NT)]
    row = (f'⟨{s}, {u}, {v}, {b},\n    [{", ".join(map(str, S))}],\n    {E1}, {y}, {Er}, {Lm}, {E}, {lo}⟩')
    tay = (f'⟨{"true" if pos else "false"}, {t}, {a.numerator}, {q},\n    [{", ".join(map(str, L))}],\n'
           f'    {I100(mp.log(mq(a)))}⟩')
    return row, tay, (errc, errp, y, p), (float(mp.log(mq(Q(E, lo)), 2)) if lo else None)


def zero(ws, info, k, m):
    """`Mathri.Special.F64.TayRow.zeroOK`."""
    errc, errp, y, _ = info
    Er, Lm = er.ker2(CFG, (2 ** (256 - k), 2 ** (255 - k), 0, 0, 54), ws[:12], 0)
    lhs = (Q(Er, 2 ** 256) + errc) * 2 ** (k + 1) + errp
    rhs = Q(1, 2 ** 54) * (Q(m, 2 ** 10) - errp - (Q(abs(y), 2 ** 120) + Q(1, 2 ** 107)) * 2 ** (k + 1))
    return Er, Lm, lhs <= rhs


HEAD = '''/-
Generated by `tools/gen/expint/gen_dilog64.py`; do not edit.

%s
-/
module

%s

@[expose] public section

namespace %s

'''


def table():
    return [w for j in range(224) for w in words(j)]


def data(T):
    body = ',\n    '.join(', '.join(f'0x{w:016x}#64' for w in T[i:i + 4]) for i in range(0, len(T), 4))
    put(f'{DIR}/Data.lean', HEAD % (
        'The table of the binary64 `dilog` (`Mathri.Special.Dilog.F64.dlF`): 224 rows of 13 words, then zeros up to 4096 words.',
        'public import Mathri.IR', f'{NS}.Data') +
        f'set_option maxRecDepth 100000 in\ndef T : List (BitVec 64) :=\n  [{body}] ++ List.replicate 1184 0#64\n\nend {NS}.Data\n')


def rows(T):
    worst = -999
    for n in range(224 // PER):
        o = HEAD % (f'The checks of the rows {n * PER} to {n * PER + PER - 1} of the table of the binary64 `dilog`.',
                    f'public import {NS}.Cells\npublic import {NS}.Data', f'{NS}.Cert.Rows{n}')
        o += f'open Mathri.Erf Mathri.Special.F64 {NS}\n\nset_option maxRecDepth 100000\n\n'
        for j in range(n * PER, n * PER + PER):
            if j in SKIP:
                continue
            ws = T[13 * j:13 * j + 13]
            row, tay, info, rel = cert(j, ws)
            o += f'def C{j} : TayRow.RowC := {row}\n\ndef D{j} : TayC := {tay}\n\n'
            o += f'theorem tay{j} : tayOK D{j} C{j} = true := by decide +kernel\n\n'
            if j != ZERO:
                worst = max(worst, rel)
                o += f'theorem ok{j} : rowChk Data.T {j} D{j} C{j} = true := by decide +kernel\n\n'
                continue
            p, b, s = info[3], zrange(j)[3], zrange(j)[0]
            m = int((abs(p[0]) - Q(b, 2 ** s) * er.pabs(p[1:], Q(b, 2 ** s))) * 2 ** 10)
            zs = []
            for k in range(1, 60):
                Er, Lm, ok = zero(ws, info, k, m)
                if not ok:
                    print('zero: slope', m / 1024, 'checks for k = 1 to', k - 1)
                    break
                zs.append((Er, Lm))
            o += f'theorem poly{j} : zeroChk Data.T D{j} C{j} {m} = true := by decide +kernel\n\n'
            o += '/-- The bounds of the rounding errors for `k = 1, 2, …`. -/\n'
            o += 'def zs : List (ℕ × ℕ) :=\n  [' + ',\n    '.join(f'({a}, {b})' for a, b in zs) + ']\n\n'
            o += (f'theorem zok : ∀ i < {len(zs)}, TayRow.zeroOK (rowWs Data.T {j}) C{j} {m} (i + 1) (zs.getD i (0, 0)).1 '
                  '(zs.getD i (0, 0)).2 = true := by decide +kernel\n\n')
        o += f'end {NS}.Cert.Rows{n}\n'
        put(f'{DIR}/Cert/Rows{n}.lean', o)
    print('worst regular row: error 2^%.2f of the value' % worst)


# ---- the kernels

def pser(x, g, n=60):
    return sum(x ** k * g(k) for k in range(n))


def B2(x):
    """(Li2(x) - x)/x^2."""
    return pser(x, lambda k: 1 / mp.mpf(k + 2) ** 2)


def A2(x):
    """(-log(1 - x) - x)/x^2."""
    return pser(x, lambda k: 1 / mp.mpf(k + 2))


def coefs(f, r, n):
    k = fit(f, lambda z: mp.mpf(1), r * (1 + mp.mpf(2) ** -20), range(n), it=8)
    return [word(k[i]) for i in range(n)]


def small(fma, ws):
    """r, on [x]: Li2(x) = x + x*r."""
    K = Kernel({'x': av(Q(1, 16) * (1 + Q(1, 2 ** 20)))}, fma)
    x = K.v['x']
    r = K.mul('r', x, K.poly('p', x, ws, {}))
    return K, [r]


def near(fma, wa, wb, k=3):
    """(s, l), on [t, rh, d]: Li2(1 - t) = pi^2/6 + t*(L*(1 + t*A) - (1 + t*B)), L = rh + d = log|t|."""
    K = Kernel({'t': av(Q(1, 2 ** k), Q(1, 2 ** (k + 1)), 0, 0, 53), 'rh': av((k + 1) * Q(7, 10), k * Q(69, 100)),
                'd': av((k + 1) * Q(35, 10 ** 5), 0, (k + 1) * Q(7, 10) / 2 ** 61)}, fma)
    t, rh, d = [K.v[z] for z in ('t', 'rh', 'd')]
    pw = {}
    a = K.poly('a', t, wa, pw)
    b = K.poly('b', t, wb, pw)
    y = K.add('y', rh, d)
    u, ue = K.two('u', 'ue', rh, K.c(word(-1.0)))
    P, e = K.prod('p', 'pe', t, u)
    w = K.ma('w', y, a, -b)
    w1 = K.add('w1', ue, d)
    w2 = K.ma('w2', t, w, w1)
    L = K.ma('l', t, w2, e)
    ph, pl = er.dd(mp.pi ** 2 / 6)
    s, e1 = K.two('s', 'se', K.c(ph), P)
    l0 = K.add('l0', L, K.c(pl))
    return K, [s, K.add('ll', e1, l0)]


def far(fma, pos, ws, rng=None):
    """(s, l), on [q, rh, h, d, ch, cl]: C - L^2/2 - q*(1 + q*S), C = ch + cl, L = rh + d = log|x|, q = 1/x, h = -rh/2."""
    lo, hi = rng or (Q(277, 100) if pos else Q(27, 10), Q(4))
    w = er.dd(mp.pi ** 2 / 3 if pos else -mp.pi ** 2 / 6)
    m, l, e, p, g = er.cst(w[1])
    K = Kernel({'q': av(Q(1001, 15000), 0, Q(1, 14 * 2 ** 53)), 'rh': av(hi * Q(1001, 1000), lo * Q(999, 1000)),
                'h': av(hi * Q(1001, 2000), lo * Q(999, 2000)), 'd': av(hi / 2000, 0, hi / 2 ** 61),
                'ch': er.cst(w[0]), 'cl': (m + 2 ** 152, l - 2 ** 152, 2 ** 152, p, g)}, fma)
    q, rh, h, d, ch, cl = [K.v[z] for z in ('q', 'rh', 'h', 'd', 'ch', 'cl')]
    P, e = K.prod('p', 'pe', rh, h)
    r = K.mul('r', q, K.poly('a', q, ws, {}))
    lq = K.ma('lq', q, r, q)
    y = K.ma('y', d, K.c(word(.5)), rh)
    e2 = K.ma('e2', -d, y, e)
    s, e1 = K.two('s', 'se', P, ch)
    l0 = K.sub('l0', cl, lq)
    l1 = K.add('l1', e2, l0)
    return K, [s, K.add('ll', e1, l1)]


def ops():
    wsm = coefs(B2, mp.mpf(1) / 16, 9)
    wa, wb = coefs(A2, mp.mpf(1) / 8, 12), coefs(B2, mp.mpf(1) / 8, 11)
    wf = coefs(B2, mp.mpf(1) / 15, 9)

    def sup(f, ws, r):
        return max(abs(mp.polyval([mq(Q(dq(w))) for w in ws[::-1]], x) - f(x))
                   for x in [r * mp.cos(mp.pi * i / 60) for i in range(61)])

    def l2(x):
        return '2^%.2f' % float(mp.log(x, 2))
    print('small: r', l2(sup(B2, wsm, mp.mpf(1) / 16) / 16), 'near: A', l2(sup(A2, wa, mp.mpf(1) / 8) / 64 * mp.log(8)),
          'B', l2(sup(B2, wb, mp.mpf(1) / 8) / 64), 'far', l2(sup(B2, wf, mp.mpf(1) / 15) / 225))
    o = HEAD % ('The straight-line programs of the binary64 `dilog` (`Mathri.IR.SL`), each with FMA and without (`…N`).',
                'public import Mathri.IR.SL', NS) + 'open Mathri.IR\n\n'
    for nm, doc, f in (('small', '`r` on `[x]`: `Li₂(x) = x + x·r`.', lambda b: small(b, wsm)),
                       ('near', '`(s, l)` on `[t, rh, d]`: `Li₂(1 - t) = π²/6 + t·(L·(1 + t·A) - (1 + t·B))`, `L = rh + d = log|t|`.',
                        lambda b: near(b, wa, wb)),
                       ('far', '`(s, l)` on `[q, rh, h, d, ch, cl]`: `C - L²/2 - q·(1 + q·S)`, `C = ch + cl`, `L = rh + d = log|x|`,\n'
                        '`q = 1/x`, `h = -rh/2`.', lambda b: far(b, True, wf))):
        for b in (True, False):
            K, out = f(b)
            names = []
            for x in K.out:
                h = x.split(' := ')[0].strip('()')
                names += [n.strip() for n in h.split(',')]
            ix = [names[::-1].index(v.name) for v in out]
            print(nm, b, len(K.out), 'operations, results at', ix, 'errors', [l2(mq(Q(max(v.b[2], 1), 2 ** 256))) for v in out])
            o += f'/-- {doc}{"" if b else " Without FMA."} -/\n' if b else '/-- The same without FMA. -/\n'
            o += f'def {nm}Ops{"" if b else "N"} : List SL.Op := ' + K.text() + '\n\n'
    for nm, ws in (('smallW', wsm), ('aW', wa), ('bW', wb), ('farW', wf)):
        o += f'/-- The coefficients. -/\ndef {nm} : List ℕ := [' + ', '.join(f'0x{w:016x}' for w in ws) + ']\n\n'
    for nm, v in (('wP6', mp.pi ** 2 / 6), ('wP3', mp.pi ** 2 / 3), ('wM6', -mp.pi ** 2 / 6)):
        o += f'def {nm}h : ℕ := 0x{er.dd(v)[0]:016x}\ndef {nm}l : ℕ := 0x{er.dd(v)[1]:016x}\n'
    put(f'{DIR}/Ops.lean', o + f'\nend {NS}\n')
    for b in (True, False):
        for k in (3, 4, 5, 10, 30, 52):
            print('near', b, k, l2(mq(Q(near(b, wa, wb, k)[1][1].b[2], 2 ** 256))))
        for pos in (True, False):
            for j in range(9):
                rng = (Q(2) ** (j + 1), Q(2) ** (j + 2)) if j else None
                print('far', b, pos, j, l2(mq(Q(far(b, pos, wf, rng)[1][1].b[2], 2 ** 256))), end=' ')
            print()


def pts():
    """The 3 numbers next to the zero, and the rows together."""
    w0 = word(float(C0)) - 1
    ys = [int(mp.nint(F(mq(Q(dq(w0 + n)))) * mp.mpf(2) ** 160)) for n in range(3)]
    o = HEAD % ('The binary64 `dilog` on the 3 numbers next to its zero: the results of the program, computed by the kernel, against\n'
                '`Li₂` (`near`).', f'public import {NS}.Fn\npublic import {NS}.Data\npublic import Mathri.Special.Dilog.Encl', f'{NS}.Cert.Pts')
    o += (f'open Mathri.F64 Mathri.IR Mathri.Erf {NS} FloatLib.Floats\n\nset_option maxRecDepth 100000\n\n'
          f'/-- The first of the numbers. -/\ndef x0 : ℕ := 0x{w0:016x}\n\n'
          '/-- `Li₂·2^160`. -/\ndef ys : List ℤ := [' + ', '.join(map(str, ys)) + ']\n\n'
          '/-- The result on the number `n`. -/\ndef runN (b : Bool) (n : ℕ) : ℕ :=\n'
          '  let x : Binary64 := ExecFloat.Binary.ofNatBits (x0 + n)\n  let r := rowF b Data.T x (d64 wO.toNat - x)\n'
          '  ExecFloat.Binary.toNatBits (r.1 + r.2)\n\n'
          'theorem near : ∀ n < 3, isFinW (x0 + n) = true ∧ dlOK 180 170 140 240 (dq (x0 + n)) ((ys.getD n 0 : ℚ) / 2 ^ 160) (1 / 2 ^ 120) = true := by\n'
          '  decide +kernel\n\n'
          'theorem run : ∀ b : Bool, ∀ n < 3, isFinW (runN b n) = true ∧\n'
          '    |dq (runN b n) - (ys.getD n 0 : ℚ) / 2 ^ 160| + 1 / 2 ^ 120 ≤ 1 / 2 ^ 53 * (|(ys.getD n 0 : ℚ) / 2 ^ 160| - 1 / 2 ^ 120) := by\n'
          f'  decide +kernel\n\nend {NS}.Cert.Pts\n')
    put(f'{DIR}/Cert/Pts.lean', o)
    o = HEAD % ('The checks of the rows of the table of the binary64 `dilog`, together.',
                f'public import {NS}.Cells\n' + '\n'.join(f'public import {NS}.Cert.Rows{n}' for n in range(224 // PER)), f'{NS}.Cert')
    o += (f'open {NS}\n\ntheorem rows_ok : RowsOK Data.T := by\n  intro j hj h46 h47 h48 h215\n  match j, hj, h46, h47, h48, h215 with\n')
    for j in range(224):
        if j in SKIP or j == ZERO:
            o += f'  | {j}, ' + ', '.join('h' if i == j else '_' for i in (0, 46, 47, 48, 215)) + ' => exact absurd rfl h\n'
        else:
            R = f'Rows{j // PER}'
            o += f'  | {j}, _, _, _, _, _ => exact ⟨{R}.D{j}, {R}.C{j}, {R}.tay{j}, {R}.ok{j}⟩\n'
    o += '  | n + 224, h, _, _, _, _ => exact absurd h (by omega)\n'
    put(f'{DIR}/Cert.lean', o + f'\nend {NS}.Cert\n')


RUNS = r'''/-- The bounds for `1/2^(k+1) ≤ |t| ≤ 1/2^k`. -/
def nearAV (k : ℕ) : List SL.AV :=
  [⟨2 ^ (256 - k), 2 ^ (255 - k), 0, 0, 53⟩, ⟨(k + 1) * 2 ^ 256 * 7 / 10 + 1, k * 2 ^ 256 * 69 / 100, 0, 0, 1074⟩,
    ⟨(k + 1) * 2 ^ 256 * 35 / 10 ^ 5 + 1, 0, (k + 1) * 2 ^ 195 * 7 / 10 + 1, 0, 1074⟩]

theorem near_run : ∀ k < 50, outOK nearOps (nearAV (k + 3)) 3 (2 ^ 201) = true ∧
    outOK nearOpsN (nearAV (k + 3)) 3 (2 ^ 201) = true := by decide +kernel

/-- The bounds of `log|x|` in the range `j`, in thousandths. -/
def farLo (pos : Bool) (j : ℕ) : ℕ := if j = 0 then (if pos then 2770 else 2700) else 1000 * 2 ^ (j + 1)
def farHi (j : ℕ) : ℕ := 1000 * 2 ^ (j + 2)

/-- The bounds of the inputs. -/
def farAV (pos : Bool) (j : ℕ) : List SL.AV :=
  [⟨2 ^ 256 * 1001 / 15000 + 1, 0, 2 ^ 203 / 14 + 1, 0, 1074⟩,
    ⟨farHi j * 2 ^ 256 * 1001 / 10 ^ 6 + 1, farLo pos j * 2 ^ 256 * 999 / 10 ^ 6, 0, 0, 1074⟩,
    ⟨farHi j * 2 ^ 256 * 1001 / (2 * 10 ^ 6) + 1, farLo pos j * 2 ^ 256 * 999 / (2 * 10 ^ 6), 0, 0, 1074⟩,
    ⟨farHi j * 2 ^ 256 / (2 * 10 ^ 6) + 1, 0, farHi j * 2 ^ 195 / 1000 + 1, 0, 1074⟩,
    (SL.cst (cW pos).1).getD ⟨0, 0, 0, 0, 0⟩, (SL.cstE (cW pos).2 (2 ^ 152)).getD ⟨0, 0, 0, 0, 0⟩]

/-- The error, in `2^-256`. -/
def farE (j : ℕ) : ℕ := if j = 0 then 86 * 2 ^ 202 / 100 else 2 ^ (2 * j + 203) / 2

theorem far_run : ∀ j < 9, ∀ pos : Bool, outOK farOps (farAV pos j) 4 (farE j) = true ∧
    outOK farOpsN (farAV pos j) 4 (farE j) = true := by decide +kernel
'''


def runs():
    """The rounding errors of the kernels `near` and `far`."""
    put(f'{DIR}/Cert/Runs.lean', HEAD % (
        'The rounding errors of the kernels of the binary64 `dilog` next to 1 and far from it, computed by the kernel.',
        f'public import {NS}.Fn\npublic import Mathri.Special.F64.SLRun', NS) +
        'open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64\n\n' + RUNS + f'\nend {NS}\n')


def main():
    a = sys.argv[1:] or ['rows', 'ops', 'pts', 'runs']
    if 'rows' in a:
        T = table()
        data(T)
        rows(T)
    if 'ops' in a:
        ops()
    if 'pts' in a:
        pts()
    if 'runs' in a:
        runs()


if __name__ == '__main__':
    main()
