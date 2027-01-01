#!/usr/bin/env python3
"""The tables of the binary64 `si` and `ci` (docs/si.md) and the data of their checks: writes
Mathri/Special/Si/F64/{Data,DataFG,Cert/*}.lean and Mathri/Special/Ci/F64/{Data,Cert/*}.lean.

Rows of 16 words, the kernel's 12 of tools/gen/common/erfrow.py and the center:
  T of each     F(c + z), 1/4 <= x < 8, 16 to a binade; those of the zeros of ci centered at the double next to each
  A of both     0 to 16: x*f(x), 17 to 33: x*g(x), in w = 1/x, c = k/128 (f, g the auxiliary functions, DLMF 6.7.13)
usage: .venv-win/Scripts/python.exe -X utf8 tools/gen/expint/gen_sici64.py [--dry]
"""
import copy
import math
import os
import sys
from fractions import Fraction as Q

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import logrow as lr  # noqa: E402
from cellfit import word  # noqa: E402
from erfcell import dq  # noqa: E402
from logrow import put  # noqa: E402

mp.mp.prec = 900
GEN = 'gen_sici64.py'
NE = 'Mathri.Special.Expint.F64'
NS = 'Mathri.Special.Si.F64'
P0, E8, N8 = 384, Q(1, 2 ** 125), 78
CXN = (128, 560)
NZ = 8  # the 2*NZ - 1 numbers next to a zero of ci, |z| < 2^-kz(c), are checked one by one
PA, NA, XA, SA, NI = 200, 54, Q(33, 256), 10, 66  # the polynomials in w: degree NA, w <= XA = 2*NI/2^SA
PER = 8
WZ = Q(1, 32)  # so near a zero of ci from 2 on a row is centered at it


def kz(c):
    return 50 if c < 1 else 48 if c < 4 else 47


def tc(e, m):
    """The coefficient of t^m/m! in sin t (e = 0) or cos t."""
    return ((0, 1, 0, -1), (1, 0, -1, 0))[e][m % 4]


def series(e, n, X, P, d):
    """The coefficients of the series over x, and that of the constant."""
    W = [int(mp.nint(mp.mpf(tc(e, k + 1)) / ((k + 1) * mp.factorial(k + 1)) * mp.mpf(2) ** P)) for k in range(n)]
    r = Q(1, 2 ** 126) + Q(X ** n, 1) / int(mp.factorial(n + 1)) * 3 ** X * X + Q(X ** n * X * n, 2 ** P)
    assert r <= d, (n, X, float(mp.log(lr.mq(r), 2)))
    return [-e * int(mp.nint(-mp.euler * mp.mpf(2) ** P))] + W


def aux():
    """x*f and x*g in w = 1/x, but for their constant terms 1 and 0, and the bounds of the residuals."""
    memo = {}

    def fg(w):
        if w not in memo:
            x = 1 / w
            s, c, S, C = mp.sin(x), mp.cos(x), mp.si(x) - mp.pi / 2, mp.ci(x)
            memo[w] = ((C * s - S * c) / w, -(S * s + C * c) / w)
        return memo[w]
    p = lr.poly(lambda w: (fg(w)[0] - 1) / w, XA, NA, PA)
    q = lr.poly(lambda w: fg(w)[1] / w, XA, NA, PA)
    P, G = [2 ** PA] + p, [0] + q

    def add(a, b):
        n = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

    def wd(a):
        return [i * x for i, x in enumerate(a)]
    r1 = add(q, [-x for x in add(P, wd(P))])
    r2 = [-x for x in add(p, add(G, wd(G)))]
    return p, q, lr.sup_p(SA, NI, r1), lr.sup_p(SA, NI, r2)


def main():
    dry = '--dry' in sys.argv
    p, q, E1, E2 = aux()
    ea = Q(E1 + E2, 2 ** PA)
    b = 0
    while Q(1, 2 ** (b + 1)) >= ea:
        b += 1
    print('auxiliary functions: residual', float(mp.log(lr.mq(ea), 2)))
    Hf = lr.Ser(0, PA, [2 ** PA] + p, XA, Q(1, 2 ** b), 'Hf')
    Hg = lr.Ser(0, PA, [0] + q, XA, Q(1, 2 ** b), 'Hg')
    ar = []
    for D in (Hf, Hg):
        for k in range(17):
            r = lr.Row(D, Q(k, 128), 8, 0, 1, nt=30)
            r.w = (word(float(max(Q(0), Q(2 * k - 1, 256)))), word(float(Q(2 * k + 1, 256))))
            r.txt = r.cert()
            ar.append(r)
    for i, nm in ((0, 'x*f'), (17, 'x*g')):
        print(nm, 'worst error 2^%.2f' % float(mp.log(max(r.E for r in ar[i:i + 17]), 2) - 100),
              'worst low part 2^%.2f' % float(mp.log(max(r.Lm for r in ar[i:i + 17]), 2) - 256))
    if not dry:
        auxfiles(p, q, E1, E2, b, ar)
    for e, func, F in ((0, 'Si', mp.si), (1, 'Ci', mp.ci)):
        D8 = lr.Ser(e, P0, series(e, N8, 8, P0, E8), 8, E8, f'{func}8')
        # next to the first two zeros the kernel errs less around the neighbour of the double nearest to the zero
        Z = [z if s is None else math.nextafter(z, s) for z, s in
             ((float(mp.findroot(mp.ci, z)), s) for z, s in ((0.6165, 0), (3.3842, 9), (6.427, None)))] if e else []
        rows, zs = [], []
        for j in range(80):
            g = (j >> 4) - 2
            lo = Q(16 + (j & 15), 16) * Q(2) ** g
            h = Q(2) ** (g - 5)
            z = [z for z in Z if lo - WZ <= Q(z) < lo + 2 * h + WZ] if g == 1 else [z for z in Z if lo <= Q(z) < lo + 2 * h]
            if z:
                c = Q(z[0])
                zs.append(j)
                s = 12
                a, b = (lo - c) * 2 ** s // 1, -(-(lo + 2 * h - c) * 2 ** s // 1)
                b += (a + b) % 2
                r = lr.Row(D8, c, s, int(a + b) // 2, int(b - a) // 2, zero=True, nt=26)
            else:
                r = lr.Row(D8, lo + h, 5 - g, 0, 1, nt=26)
            r.w = (word(float(lo)), word(float(lo + 2 * h)))
            r.far = None
            if z and not lo <= c < lo + 2 * h:  # the half further from the zero is checked as other rows are
                assert c > lo + 2 * h
                far = sub(r, lo, lo + h)
                r = sub(r, lo + h, lo + 2 * h)
                r.far = far
            rows.append(r)
        worst = (-99, 0)
        for r in rows:
            r.txt = r.cert()
            if not r.zero and r.rel() > -54.5:
                print(func, 'row', float(r.c), r.rel())
            if r.zero:
                print(func, 'zero row', rows.index(r), 'slope', r.slope() / 1024)
            else:
                worst = max(worst, (r.rel(), float(r.c)))
        print(func, 'worst row', worst)
        if not dry:
            files(e, func, F, D8, rows, zs)


def sub(r, lo, hi):
    """The row r between lo and hi."""
    n = copy.copy(r)
    a, b = (lo - r.c) * 2 ** r.s // 1, -(-(hi - r.c) * 2 ** r.s // 1)
    b += (a + b) % 2
    n.u, n.v = int(a + b) // 2, int(b - a) // 2
    n.b = max(abs(n.u + n.v), abs(n.v - n.u))
    n.q = r.s - (n.b - 1).bit_length()
    n.w = (word(float(lo)), word(float(hi)))
    return n


def auxfiles(p, q, E1, E2, b, ar):
    T = []
    for r in ar:
        T += r.ws + [0, 0, 0]
    dr = 'Mathri/Special/Si/F64'
    put(f'{dr}/DataFG.lean', lr.HEAD % (GEN, 'The auxiliary functions of the binary64 `si` and `ci` for `x ≥ 8`, `x·f(x)` and `x·g(x)`: 34 rows of 16 words.',
                                         'public import Mathri.IR', f'{NS}.DataFG') + lr.chunks(T) + f'\nend {NS}.DataFG\n')
    o = lr.HEAD % (GEN, 'Polynomials for `x·f(x)` and `x·g(x)` in `w = 1/x`, and the checks of their residuals.', f'public import {NS}.FG\npublic import Mathri.Special.Real.CompCells',
                   f'{NS}.Cert.SerFG')
    o += f'open Mathri.Poly Mathri.Special.F64.LogRow {NS}\n\nset_option maxRecDepth 100000\n\nset_option exponentiation.threshold 3000\n\n'
    o += f'def pf : List ℤ :=\n{lr.ints(p)}\n\ndef pg : List ℤ :=\n{lr.ints(q)}\n\n'
    o += f'def Hf : Ser := ⟨0, {PA}, (2 ^ {PA} : ℕ) :: pf, {XA}, 1 / 2 ^ {b}⟩\n\ndef Hg : Ser := ⟨0, {PA}, 0 :: pg, {XA}, 1 / 2 ^ {b}⟩\n\n'
    o += lr.cells('r1', f'res1 {PA} pf pg', SA, NI, E1, f'supR1 {PA} pf pg {SA} {NI} {E1}', 'supR1')
    o += lr.cells('r2', 'res2 pf pg', SA, NI, E2, f'supR2 pf pg {SA} {NI} {E2}', 'supR2')
    o += (f'theorem hfg : LogFn fw Hf ∧ LogFn gw Hg :=\n  fg_spec r1 r2 (by decide +kernel) (by decide +kernel)\n\n'
          f'end {NS}.Cert.SerFG\n')
    put(f'{dr}/Cert/SerFG.lean', o)
    imp = f'public import {NS}.FGRow\npublic import {NS}.DataFG\npublic import {NS}.Cert.SerFG'
    opn = f'open Mathri.Erf Mathri.Special.F64.LogRow {NS} {NS}.Cert.SerFG\n\nset_option maxRecDepth 100000\n\n'
    W = lambda j: f'(rowW DataFG.T (rowS ({j})) (rowS ({j}))) (rwAt DataFG.T (rowS ({j})) 12)'  # noqa: E731
    for n, a, D, doc in ((0, 0, 'Hf', 'x·f(x)'), (1, 17, 'Hg', 'x·g(x)')):
        o = lr.HEAD % (GEN, f'The checks of the rows of `{doc}` for the binary64 `si` and `ci`.', imp, f'{NS}.Cert.FG{n}') + opn
        for j in range(a, a + 17):
            r = ar[j]
            o += f'def C{j} : RowCert := {r.txt}\n\n'
            o += (f'theorem ok{j} : fgOK {D} {W(j)}\n    0x{r.w[0]:016x} 0x{r.w[1]:016x} C{j} = true := by decide +kernel\n\n')
        o += (f'/-- The rows. -/\ntheorem rows : ∀ k < 17, ∃ w0 w1 C, fgOK {D} {W(f"{a} + k")} w0 w1 C = true ∧\n    '
              'dq w0 ≤ max 0 ((k : ℚ) / 2 ^ 7 - 1 / 2 ^ 8) ∧ k / 2 ^ 7 + 1 / 2 ^ 8 ≤ dq w1\n')
        for k in range(17):
            o += f'  | {k}, _ => ⟨_, _, _, ok{a + k}, by decide +kernel⟩\n'
        o += f'  | _ + 17, h => absurd h (by omega)\n\nend {NS}.Cert.FG{n}\n'
        put(f'{dr}/Cert/FG{n}.lean', o)


def files(e, func, F, D8, rows, zs):
    me = f'Mathri.Special.{func}.F64'
    dr = f'Mathri/Special/{func}/F64'
    lo = func.lower()
    T = []
    for r in rows:
        T += r.ws + [0, 0, 0]
    put(f'{dr}/Data.lean', lr.HEAD % (GEN, f'The table of the binary64 `{lo}`: 80 rows of 16 words.', 'public import Mathri.IR', f'{me}.Data') +
        lr.chunks(T) + f'\nend {me}.Data\n')
    o = lr.HEAD % (GEN, f'The series of `{func}` on `(0, 8]`.', f'public import {NS}.Real', f'{me}.Cert.Ser')
    o += (f'open Mathri.Special.F64.LogRow {NE} {NS}\n\nset_option maxRecDepth 100000\n\nset_option exponentiation.threshold 3000\n\n')
    o += f'/-- `cR·2^{P0}`. -/\ndef C : ℤ := {int(mp.nint(-mp.euler * mp.mpf(2) ** P0))}\n\n'
    o += f'theorem c_ok : cROK {CXN[0]} {CXN[1]} C {P0} (1 / 2 ^ 126) = true := by decide +kernel\n\n'
    b = 'true' if e else 'false'
    o += f'def W : List ℤ :=\n{lr.ints(D8.U[1:])}\n\n'
    o += f'def {func}8 : Ser := ⟨{e}, {P0}, ({D8.U[0]}) :: W, 8, 1 / 2 ^ 125⟩\n\n'
    o += f'theorem w_ok : trOK {b} {P0} {e} ({D8.U[0]}) W C = true := by decide +kernel\n\n'
    o += ('theorem e_ok : 1 / 2 ^ 126 + ((8 : ℕ) : ℚ) ^ W.length / (W.length + 1).factorial * 3 ^ 8 * ((8 : ℕ) : ℚ) +\n    '
          f'((8 : ℕ) : ℚ) ^ W.length * ((8 : ℕ) : ℚ) * W.length / 2 ^ {P0} ≤ (1 / 2 ^ 125 : ℚ) := by decide +kernel\n\n')
    o += (f'theorem ser : LogFn Mathri.Special.SinInt.{lo}R {func}8 := tr_ser {b} w_ok (cROK_spec c_ok) (by norm_num) e_ok\n\n'
          f'end {me}.Cert.Ser\n')
    put(f'{dr}/Cert/Ser.lean', o)
    imp = f'public import Mathri.Special.F64.{"ZeroTop" if e else "LogCell"}\npublic import {me}.Data\npublic import {me}.Cert.Ser'
    opn = f'open Mathri.Erf Mathri.Special.F64.LogRow {me} {me}.Cert.Ser\n\nset_option maxRecDepth 100000\n\n'
    fs = range(-(-len(rows) // PER))
    for n in fs:
        js = range(n * PER, min(len(rows), n * PER + PER))
        o = lr.HEAD % (GEN, f'The checks of the rows {js[0]} to {js[-1]} of the table of the binary64 `{lo}`.', imp, f'{me}.Cert.Rows{n}') + opn
        for j in js:
            r = rows[j]
            o += f'def C{j} : RowCert := {r.txt}\n\n'
            W, wc = f'(rowW Data.T (rowS {j}) (rowS {j}))', f'(rwAt Data.T (rowS {j}) 12)'
            ends = f'0x{r.w[0]:016x} 0x{r.w[1]:016x}'
            if r.zero:
                m = r.slope()
                k0, z = r.zeros(m, kz(r.c))
                o += f'theorem ok{j} : zrowOK {func}8 {W} {wc}\n    {ends} C{j} {m} {k0} = true := by decide +kernel\n\n'
                o += '/-- The bounds of the rounding errors for each binade. -/\n'
                o += f'def zs{j} : List (ℕ × ℕ) :=\n  [' + ',\n    '.join(f'({x}, {y})' for x, y in z) + ']\n\n'
                o += (f'theorem zok{j} : ∀ i < {len(z)}, zeroOK {func}8 {W} C{j} {m} ({k0} + i)\n    '
                      f'(zs{j}.getD i (0, 0)).1 (zs{j}.getD i (0, 0)).2 = true := by decide +kernel\n\n')
                print(func, 'zero row', j, 'k0', k0)
                if r.far:
                    f = r.far
                    f.txt = f.cert()
                    mf, d = f.slope(), -(f.u + f.v)
                    Er, Lm = lr.er.ker2(lr.CFG, (f.b * 2 ** (256 - f.s), d * 2 ** (256 - f.s), 0, 0, 54), f.ws[:12], 0)
                    y = Q(2 ** f.s, d)
                    lhs = (Q(Er, 2 ** 256) + f.errc) * y + f.errp
                    rhs = Q(1, 2 ** 54) * (Q(mf, 2 ** 10) - f.errp - (Q(abs(f.y), 2 ** 120) + f.eF) * y)
                    print('its far half', float(lhs / rhs))
                    assert lhs <= rhs
                    o += f'/-- The half further from the zero. -/\ndef C{j}f : RowCert := {f.txt}\n\n'
                    o += (f'theorem ok{j}f : topOK {func}8 {W} {wc}\n    0x{f.w[0]:016x} 0x{f.w[1]:016x} C{j}f {mf} {d}\n    {Er} {Lm} = true := by decide +kernel\n\n')
            else:
                assert 2 ** 54 * r.E <= r.lo, (j, r.rel())
                o += f'theorem ok{j} : cellOK {func}8 {W} {wc}\n    {ends} C{j} = true := by decide +kernel\n\n'
        put(f'{dr}/Cert/Rows{n}.lean', o + f'end {me}.Cert.Rows{n}\n')
    if e:
        points([(j, rows[j]) for j in zs], me, dr, imp, opn)
    o = lr.HEAD % (GEN, f'The checks of all the rows of the table of the binary64 `{lo}`.',
                   ''.join(f'import {me}.Cert.Rows{n}\n' for n in fs) + imp, f'{me}.Cert.All') + opn
    W = lambda j: f'(rowW Data.T (rowS ({j})) (rowS ({j}))) (rwAt Data.T (rowS ({j})) 12)'  # noqa: E731
    o += ('/-- The rows. -/\ntheorem rows : ∀ j < 80, ' + ''.join(f'j ≠ {z} → ' for z in zs) +
          f'∃ C, cellOK {func}8 {W("j")}\n    ((0x3fd0 + j) * 2 ^ 48) ((0x3fd0 + j + 1) * 2 ^ 48) C = true\n')
    u = ', _' * len(zs)
    for j in range(80):
        if j in zs:
            o += f'  | {j}, _' + ''.join(', h' if z == j else ', _' for z in zs) + ' => absurd rfl h\n'
        else:
            o += f'  | {j}, _{u} => ⟨_, Rows{j // PER}.ok{j}⟩\n'
    o += f'  | _ + 80, h{u} => absurd h (by omega)\n\n'
    put(f'{dr}/Cert/All.lean', o + f'end {me}.Cert.All\n')


def points(zr, me, dr, imp, opn):
    """The numbers next to the zeros of ci."""
    N = 2 * NZ - 1
    o = lr.HEAD % (GEN, 'The binary64 `ci` on the 15 numbers next to each of its zeros below 8, computed by the kernel, with FMA (`resT`) and without.',
                   imp, f'{me}.Cert.Pts') + opn.replace('Cert.Ser\n', 'Cert.Ser FloatLib.Floats\n', 1)
    for j, r in zr:
        x0 = r.ws[12] - (NZ - 1)
        assert min(dq(r.ws[12] + NZ) - r.c, r.c - dq(r.ws[12] - NZ)) >= Q(1, 2 ** kz(r.c))
        res = {b: [word(float(lr.kernel(b, r.ws, Q(dq(x0 + n)) - r.c)[0])) for n in range(N)] for b in (True, False)}
        Y = [int(mp.nint(mp.ci(lr.mq(dq(x0 + n))) * mp.mpf(2) ** 130)) for n in range(N)]
        err = [float(abs(dq(res[b][n]) - Q(Y[n], 2 ** 130)) / abs(Q(Y[n], 2 ** 130)) * 2 ** 53) for b in res for n in range(N)]
        print('ci next to the zero of row', j, ': worst error', max(err))
        assert max(err) < .99
        for nm, b in (('T', True), ('F', False)):
            o += f'def res{nm}{j} : List ℕ := [' + ',\n  '.join(f'0x{w:016x}' for w in res[b]) + ']\n\n'
        o += f'/-- `Ci·2^130`. -/\ndef ys{j} : List ℤ :=\n{lr.ints(Y)}\n\n'
        for nm, b in (('T', 'true'), ('F', 'false')):
            o += (f'theorem run{nm}{j} : ∀ n < {N}, ExecFloat.Binary.toNatBits (dirF {b} Data.T (rowS {j})\n    '
                  f'(ExecFloat.Binary.ofNatBits (rwAt Data.T (rowS {j}) 12 - {NZ - 1} + n))) = res{nm}{j}.getD n 0 := by decide +kernel\n\n')
            o += (f'theorem ok{nm}{j} : ∀ n < {N}, ptOK Ci8 (rwAt Data.T (rowS {j}) 12 - {NZ - 1} + n) (res{nm}{j}.getD n 0) '
                  f'(ys{j}.getD n 0) = true := by decide +kernel\n\n')
    put(f'{dr}/Cert/Pts.lean', o + f'end {me}.Cert.Pts\n')


main()
