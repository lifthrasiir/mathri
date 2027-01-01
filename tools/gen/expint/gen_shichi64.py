#!/usr/bin/env python3
"""The tables of the binary64 `shi` and `chi` (docs/shi.md) and the data of their checks: writes
Mathri/Special/Shi/F64/{Data,Cert/*}.lean and Mathri/Special/Chi/F64/{Data,Cert/*}.lean.

Rows of 16 words, the kernel's 12 of tools/gen/common/erfrow.py and the center:
  0 to 79      F(c + z), 1/4 <= x < 8, 16 to a binade; that of the zero of chi centered at the double next to it
  80 to 136    F(c + z), c = k/4, 32 <= k <= 88
  137 to 153   x*e^-x*Ei(x) in w = 1/x, c = k/128: rows 161 to 177 of tools/gen/expint/gen_expint64.py
usage: .venv-win/Scripts/python.exe -X utf8 tools/gen/expint/gen_shichi64.py [--dry]
"""
import os
import re
import sys
from fractions import Fraction as Q

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import logrow as lr  # noqa: E402
from cellfit import word  # noqa: E402
from erfcell import dq  # noqa: E402
from logrow import put  # noqa: E402

mp.mp.prec = 900
GEN = 'gen_shichi64.py'
NE = 'Mathri.Special.Expint.F64'
NS = 'Mathri.Special.Shi.F64'
P0, P1 = 384, 800
E8, E23 = Q(1, 2 ** 125), Q(1, 2 ** 100)
CXN = (128, 560)
KZ, NZ = 50, 8  # the 2*NZ - 1 numbers next to the zero of chi, |z| < 2^-KZ, are checked one by one


def series(eps, n, X, P, d):
    """The coefficients of (bin x + eps*bin(-x))/2 over x, and that of the constant."""
    W = [int(mp.nint(mp.mpf(1 + eps * (-1) ** (k + 1)) / 2 / ((k + 1) * mp.factorial(k + 1)) * mp.mpf(2) ** P)) for k in range(n)]
    e = Q(1, 2 ** 126) + Q(X ** n, 1) / int(mp.factorial(n + 1)) * 3 ** X * X + Q(X ** n * X * n, 2 ** P)
    assert e <= d, (n, X, float(mp.log(lr.mq(e), 2)))
    G = int(mp.nint(-mp.euler * mp.mpf(2) ** P))
    return [-(1 + eps) // 2 * G] + W


def eirows():
    s = open('Mathri/Special/Expint/F64/Data.lean', encoding='utf-8').read()
    w = [int(x, 16) for x in re.findall(r'0x([0-9a-f]{16})#64', s)]
    assert len(w) == 178 * 16
    return w[161 * 16:168 * 16]  # 1/x <= 1/22 in steps of 1/128


def main():
    dry = '--dry' in sys.argv
    far = eirows()
    for eps, func, F in ((1, 'Chi', mp.chi), (-1, 'Shi', mp.shi)):
        lam = (1 + eps) // 2
        D8 = lr.Ser(lam, P0, series(eps, 78, 8, P0, E8), 8, E8, f'{func}8')
        D23 = lr.Ser(lam, P1, series(eps, 142, 23, P1, E23), 23, E23, f'{func}23')
        C0 = float(mp.findroot(mp.chi, 0.5238)) if eps == 1 else -1
        rows = []
        for j in range(80):
            e = (j >> 4) - 2
            lo = Q(16 + (j & 15), 16) * Q(2) ** e
            h = Q(2) ** (e - 5)
            if lo <= Q(C0) < lo + 2 * h:
                z0 = j
                s = 12
                a, b = (lo - Q(C0)) * 2 ** s // 1, -(-(lo + 2 * h - Q(C0)) * 2 ** s // 1)
                b += (a + b) % 2
                r = lr.Row(D8, Q(C0), s, int(a + b) // 2, int(b - a) // 2, zero=True, nt=20)
            else:
                r = lr.Row(D8, lo + h, 5 - e, 0, 1)
            r.w = (word(float(lo)), word(float(lo + 2 * h)))
            rows.append(r)
        for k in range(32, 89):
            r = lr.Row(D23, Q(k, 4), 3, 0, 1, nt=30)
            r.w = (word(float(Q(k, 4) - Q(1, 8))), word(float(Q(k, 4) + Q(1, 8))))
            rows.append(r)
        worst = {}
        for r in rows:
            r.txt = r.cert()
            if r.zero:
                print(func, 'zero row', rows.index(r), 'slope', r.slope() / 1024)
            else:
                worst[r.D.lean] = max(worst.get(r.D.lean, (-99, 0)), (r.rel(), float(r.c)))
        print(func, 'worst rows', worst)
        if dry:
            continue
        me = f'Mathri.Special.{func}.F64'
        dr = f'Mathri/Special/{func}/F64'
        T = []
        for r in rows:
            T += r.ws + [0, 0, 0]
        T += far
        put(f'{dr}/Data.lean', lr.HEAD % (GEN, f'The table of the binary64 `{func.lower()}` (tools/gen/expint/gen_shichi64.py): 144 rows of 16 words.',
                                          'public import Mathri.IR', f'{me}.Data') + lr.chunks(T) + f'\nend {me}.Data\n')
        imp = f'public import Mathri.Special.F64.LogCell\npublic import {me}.Data\npublic import {me}.Cert.Ser'
        opn = f'open Mathri.Erf Mathri.Special.F64.LogRow {me} {me}.Cert.Ser\n\nset_option maxRecDepth 100000\n\n'
        # the series
        o = lr.HEAD % (GEN, f'The series of `{func}` on `(0, 8]` and on `(0, 23]`.', f'public import {NS}.Real', f'{me}.Cert.Ser')
        o += (f'open Mathri.Special.F64.LogRow {NE} {NS} Mathri.Special.Expint\n\nset_option maxRecDepth 100000\n\n'
              'set_option exponentiation.threshold 3000\n\n')
        for n, P in ((8, P0), (23, P1)):
            o += f'/-- `cR·2^{P}`. -/\ndef C{n} : ℤ := {int(mp.nint(-mp.euler * mp.mpf(2) ** P))}\n\n'
            o += f'theorem c_ok{n} : cROK {CXN[0]} {CXN[1]} C{n} {P} (1 / 2 ^ 126) = true := by decide +kernel\n\n'
        for D in (D8, D23):
            n, X, P = D.lean, D.X, D.P
            o += f'def W{n} : List ℤ :=\n{lr.ints(D.U[1:])}\n\n'
            o += f'def {n} : Ser := ⟨{lam}, {P}, ({D.U[0]}) :: W{n}, {X}, 1 / 2 ^ {D.e.denominator.bit_length() - 1}⟩\n\n'
            o += f'theorem w_{n} : coefOK ({eps}) {P} {lam} ({D.U[0]}) W{n} C{X} = true := by decide +kernel\n\n'
            o += (f'theorem e_{n} : 1 / 2 ^ 126 + (({X} : ℕ) : ℚ) ^ W{n}.length / (W{n}.length + 1).factorial * 3 ^ {X} * '
                  f'(({X} : ℕ) : ℚ) +\n    (({X} : ℕ) : ℚ) ^ W{n}.length * (({X} : ℕ) : ℚ) * W{n}.length / 2 ^ {P} ≤ '
                  f'(1 / 2 ^ {D.e.denominator.bit_length() - 1} : ℚ) := by decide +kernel\n\n')
            sd = '.inl' if eps == 1 else '.inr'
            fn = 'Mathri.Special.Shi.shiR' if eps == -1 else 'Mathri.Special.Chi.chiR'
            hy = 'shiR_eq_hyp' if eps == -1 else 'chiR_eq_hyp'
            o += (f'theorem s_{n} : LogFn {fn} {n} := fun x h0 hx => by\n  rw [{hy} h0]\n  '
                  f'exact hyp_ser ({sd} rfl) w_{n} (cROK_spec c_ok{X}) (by norm_num) e_{n} x h0 hx\n\n')
        o += f'end {me}.Cert.Ser\n'
        put(f'{dr}/Cert/Ser.lean', o)
        # the rows
        PER = 8
        files = range(-(-len(rows) // PER))
        for n in files:
            js = range(n * PER, min(len(rows), n * PER + PER))
            o = lr.HEAD % (GEN, f'The checks of the rows {js[0]} to {js[-1]} of the table of the binary64 `{func.lower()}`.', imp,
                           f'{me}.Cert.Rows{n}') + opn
            for j in js:
                r = rows[j]
                o += f'def C{j} : RowCert := {r.txt}\n\n'
                W, wc = f'(rowW Data.T (rowS {j}) (rowS {j}))', f'(rwAt Data.T (rowS {j}) 12)'
                ends = f'0x{r.w[0]:016x} 0x{r.w[1]:016x}'
                if r.zero:
                    m = r.slope()
                    k0, zs = r.zeros(m, KZ)
                    o += f'theorem ok{j} : zrowOK {r.D.lean} {W} {wc}\n    {ends} C{j} {m} {k0} = true := by decide +kernel\n\n'
                    o += '/-- The bounds of the rounding errors for each binade. -/\n'
                    o += f'def zs{j} : List (ℕ × ℕ) :=\n  [' + ',\n    '.join(f'({a}, {b})' for a, b in zs) + ']\n\n'
                    o += (f'theorem zok{j} : ∀ i < {len(zs)}, zeroOK {r.D.lean} {W} C{j} {m} ({k0} + i)\n    '
                          f'(zs{j}.getD i (0, 0)).1 (zs{j}.getD i (0, 0)).2 = true := by decide +kernel\n\n')
                    print(func, 'zero row k0', k0)
                else:
                    assert 2 ** 54 * r.E <= r.lo, (j, r.rel())
                    o += f'theorem ok{j} : cellOK {r.D.lean} {W} {wc}\n    {ends} C{j} = true := by decide +kernel\n\n'
            put(f'{dr}/Cert/Rows{n}.lean', o + f'end {me}.Cert.Rows{n}\n')
        if eps == 1:
            points(rows[z0], z0, me, dr, imp, opn)
        o = lr.HEAD % (GEN, f'The checks of all the rows of the table of the binary64 `{func.lower()}`.',
                       ''.join(f'import {me}.Cert.Rows{n}\n' for n in files) + imp + f'\npublic import {NE}.Data', f'{me}.Cert.All') + opn
        W = lambda j: f'(rowW Data.T (rowS ({j})) (rowS ({j}))) (rwAt Data.T (rowS ({j})) 12)'  # noqa: E731
        o += ('/-- The rows below 8. -/\ntheorem lo_rows : ∀ j < 80, ' + ('j ≠ %d → ' % z0 if eps == 1 else '') +
              f'∃ C, cellOK {func}8 {W("j")}\n    ((0x3fd0 + j) * 2 ^ 48) ((0x3fd0 + j + 1) * 2 ^ 48) C = true\n')
        for j in range(80):
            if eps == 1 and j == z0:
                o += f'  | {j}, _, h => absurd rfl h\n'
            else:
                o += f'  | {j}, _{", _" if eps == 1 else ""} => ⟨_, Rows{j // PER}.ok{j}⟩\n'
        o += f'  | _ + 80, h{", _" if eps == 1 else ""} => absurd h (by omega)\n\n'
        o += ('/-- The rows from 8 on. -/\ntheorem hi_rows : ∀ k < 57, ∃ w0 w1 C, '
              f'cellOK {func}23 {W("80 + k")} w0 w1 C = true ∧\n    '
              'dq w0 ≤ (32 + k) / 2 ^ 2 - 1 / 2 ^ 3 ∧ (32 + k) / 2 ^ 2 + 1 / 2 ^ 3 ≤ dq w1\n')
        for k in range(57):
            o += f'  | {k}, _ => ⟨_, _, _, Rows{(80 + k) // PER}.ok{80 + k}, by decide +kernel⟩\n'
        o += '  | _ + 57, h => absurd h (by omega)\n\n'
        o += ('/-- The rows for large `x` are those of `expint`. -/\ntheorem far_rows : ∀ k < 7, '
              'rowW Data.T (rowS (137 + k)) (rowS (137 + k)) =\n    '
              f'rowW {NE}.Data.T (rowS (161 + k)) (rowS (161 + k)) ∧\n    '
              f'rwAt Data.T (rowS (137 + k)) 12 = rwAt {NE}.Data.T (rowS (161 + k)) 12 := by decide +kernel\n\n')
        put(f'{dr}/Cert/All.lean', o + f'end {me}.Cert.All\n')


def points(r, z0, me, dr, imp, opn):
    """The numbers next to the zero of chi."""
    N = 2 * NZ - 1
    x0 = r.ws[12] - (NZ - 1)
    assert min(dq(r.ws[12] + NZ) - r.c, r.c - dq(r.ws[12] - NZ)) >= Q(1, 2 ** KZ)
    res = {b: [word(float(lr.kernel(b, r.ws, Q(dq(x0 + n)) - r.c)[0])) for n in range(N)] for b in (True, False)}
    Y = [int(mp.nint(mp.chi(lr.mq(dq(x0 + n))) * mp.mpf(2) ** 130)) for n in range(N)]
    err = [float(abs(dq(res[b][n]) - Q(Y[n], 2 ** 130)) / abs(Q(Y[n], 2 ** 130)) * 2 ** 53) for b in res for n in range(N)]
    print('chi next to the zero: worst error', max(err))
    assert max(err) < .99
    o = lr.HEAD % (GEN, 'The binary64 `chi` on the 15 numbers next to its zero, computed by the kernel, with FMA (`resT`) and without.',
                   imp, f'{me}.Cert.Pts') + opn.replace('Cert.Ser\n', 'Cert.Ser FloatLib.Floats\n', 1)
    for nm, b in (('T', True), ('F', False)):
        o += f'def res{nm} : List ℕ := [' + ',\n  '.join(f'0x{w:016x}' for w in res[b]) + ']\n\n'
    o += f'/-- `Chi·2^130`. -/\ndef ys : List ℤ :=\n{lr.ints(Y)}\n\n'
    for nm, b in (('T', 'true'), ('F', 'false')):
        o += (f'theorem run{nm} : ∀ n < {N}, ExecFloat.Binary.toNatBits (dirF {b} Data.T (rowS {z0})\n    '
              f'(ExecFloat.Binary.ofNatBits (rwAt Data.T (rowS {z0}) 12 - {NZ - 1} + n))) = res{nm}.getD n 0 := by decide +kernel\n\n')
        o += (f'theorem ok{nm} : ∀ n < {N}, ptOK Chi8 (rwAt Data.T (rowS {z0}) 12 - {NZ - 1} + n) (res{nm}.getD n 0) '
              '(ys.getD n 0) = true := by decide +kernel\n\n')
    put(f'{dr}/Cert/Pts.lean', o + f'end {me}.Cert.Pts\n')


main()
