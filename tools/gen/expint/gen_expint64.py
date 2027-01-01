#!/usr/bin/env python3
"""The table of the binary64 `expint` and `expint_e1` (docs/expint.md) and the data of its checks: writes
Mathri/Special/Expint/F64/{Data,Cert,Cert/*}.lean.

Rows of 16 words, the kernel's 12 of tools/gen/common/erfrow.py and the center:
  0 to 63      E1(c + z), 1/4 <= x < 4, 16 to a binade
  64 to 143    Ei(c + z), 1/4 <= x < 8, the row of the zero centered at the double next to it
  144 to 160   x*e^x*E1(x) in w = 1/x, c = k/64
  161 to 177   x*e^-x*Ei(x) in w = 1/x, c = k/128
usage: .venv-win/Scripts/python.exe -X utf8 tools/gen/expint/gen_expint64.py
"""
import os
import sys
from fractions import Fraction as Q

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import logrow as lr  # noqa: E402
from cellfit import word  # noqa: E402
from erfcell import dq  # noqa: E402
from logrow import put  # noqa: E402

mp.mp.prec = 500
GEN = 'gen_expint64.py'
DIR = 'Mathri/Special/Expint/F64'
NS = 'Mathri.Special.Expint.F64'
C0 = float(mp.findroot(lambda x: mp.ei(x), 0.3725))
P0 = 384
CXN = (128, 560)
G = int(mp.nint(-mp.euler * mp.mpf(2) ** P0))


BND = '''/-- `hR_bnd` of a named series. -/
private theorem bnd {σ : ℤ} {D : Ser} (h : LogFn (hR σ) D) (hl : D.lam = 0) {s n E : ℕ} (hs : supP s n D.U E = true)
    (hX : D.X ≤ (2 * n : ℕ) / 2 ^ s) (hE : (E : ℚ) / 2 ^ D.P + D.e ≤ 2) {w : ℝ} (h0 : 0 < w) (h1 : w ≤ D.X) : |hR σ w| ≤ 2 := by
  obtain ⟨lam, P, p, X, e⟩ := D
  dsimp only at hl hs hX hE h1
  subst hl
  exact hR_bnd h hs hX hE h0 h1

'''

def series(sg, n, X):
    W = [int(mp.nint(mp.mpf(sg) ** k / ((k + 1) * mp.factorial(k + 1)) * mp.mpf(2) ** P0)) for k in range(n)]
    e = Q(1, 2 ** 126) + Q(X ** n, 1) / int(mp.factorial(n + 1)) * 3 ** X * X + Q(X ** n * X * n, 2 ** P0)
    assert e <= Q(1, 2 ** 125)
    return [-sg * G] + W


def hneg(w):
    w = mp.mpf(w)
    if w < mp.mpf(1) / 400:
        s = t = mp.mpf(1)
        for k in range(1, 200):
            u = -t * k * w
            if abs(u) >= abs(t):
                break
            t = u
            s += t
        return s
    return mp.e1(1 / w) * mp.exp(1 / w) / w


def hpos(w):
    w = mp.mpf(w)
    if w < mp.mpf(1) / 400:
        s = t = mp.mpf(1)
        for k in range(1, 400):
            u = t * k * w
            if u >= t:
                break
            t = u
            s += t
        return s
    return mp.ei(1 / w) * mp.exp(-1 / w) / w


def far(sg, f, X, n, P, s):
    p = lr.poly(f, X, n, P)
    r = [a for a in p] + [0, 0]
    d = [k * a for k, a in enumerate(p)][1:] + [0]
    for k, a in enumerate(p):
        r[k + 1] -= sg * a
        r[k + 2] -= sg * d[k]
    r[0] -= 2 ** P
    N = int(-(-Q(X) * 2 ** s // 2))
    while r and r[-1] == 0:
        r.pop()
    E = lr.sup_p(s, N, r)
    return p, N, E


def main():
    D1 = lr.Ser(-1, P0, series(-1, 60, 4), 4, Q(1, 2 ** 125), 'D1')
    Di = lr.Ser(1, P0, series(1, 78, 8), 8, Q(1, 2 ** 125), 'Di')
    XN, XP = Q(17, 64), Q(33, 256)
    pn, nn, En = far(-1, hneg, XN, 60, 160, 8)
    pp, npp, Ep = far(1, hpos, XP, 100, 190, 10)
    eN, eP = Q(1, 2 ** 80), Q(1, 2 ** 72)
    print('far residuals: 2^%.1f 2^%.1f' % (mp.log(lr.mq(Q(En, 2 ** 160)), 2), mp.log(lr.mq(Q(Ep, 2 ** 190) / (1 - XP)), 2)))
    assert Q(En, 2 ** 160) <= eN and Q(Ep, 2 ** 190) / (1 - XP) <= eP
    Hn = lr.Ser(0, 160, pn, XN, eN, 'Hn')
    Hp = lr.Ser(0, 190, pp, XP, eP, 'Hp')
    Hn.sg, Hp.sg = -1, 1
    rows = []
    for D, m in ((D1, 64), (Di, 80)):
        for j in range(m):
            e = (j >> 4) - 2
            lo = Q(16 + (j & 15), 16) * Q(2) ** e
            h = Q(2) ** (e - 5)
            if D is Di and lo <= Q(C0) < lo + 2 * h:
                z0 = len(rows)
                s = 12
                a, b = (lo - Q(C0)) * 2 ** s, (lo + 2 * h - Q(C0)) * 2 ** s
                a, b = a // 1, -(-b // 1)
                if (a + b) % 2:
                    b += 1
                r = lr.Row(D, Q(C0), s, int(a + b) // 2, int(b - a) // 2, zero=True)
            else:
                r = lr.Row(D, lo + h, 5 - e, 0, 1)
            r.w = (word(float(lo)), word(float(lo + 2 * h)))
            rows.append(r)
    for D, S, nt in ((Hn, 64, 32), (Hp, 128, 44)):
        for k in range(17):
            c, h = Q(k, S), Q(1, 2 * S)
            r = lr.Row(D, c, S.bit_length() + (k == 0), int(k == 0), 1, nt=nt)
            r.w = (word(float(c - h if k else 0)), word(float(c + h)))
            rows.append(r)
    T = []
    for r in rows:
        T += r.ws + [0, 0, 0]
    tab = ('The table of the binary64 `expint` and `expint_e1` (tools/gen/expint/gen_expint64.py): 178 rows of 16 words.')
    put(f'{DIR}/Data.lean', lr.HEAD % (GEN, tab, 'public import Mathri.IR', f'{NS}.Data') +
        lr.chunks(T) + f'\nend {NS}.Data\n')
    # the series
    o = lr.HEAD % (GEN, 'The series of `E₁` and `Ei`, and the polynomials for large `x`.', f'public import {NS}.Real\npublic import Mathri.Special.Real.CompCells', f'{NS}.Cert.Ser')
    o += f'open Mathri.Poly Mathri.Special.F64.LogRow {NS}\n\nset_option maxRecDepth 100000\n\nset_option exponentiation.threshold 2000\n\n'
    o += f'/-- `cR·2^{P0}`. -/\ndef C : ℤ := {G}\n\n'
    o += f'theorem c_ok : cROK {CXN[0]} {CXN[1]} C {P0} (1 / 2 ^ 126) = true := by decide +kernel\n\n'
    for D, sg in ((D1, -1), (Di, 1)):
        n = D.lean
        o += f'def W{n} : List ℤ :=\n{lr.ints(D.U[1:])}\n\n'
        o += f'def {n} : Ser := ⟨{D.lam}, {P0}, ({D.U[0]}) :: W{n}, {D.X}, 1 / 2 ^ 125⟩\n\n'
        o += f'theorem w_{n} : coefOK ({sg}) {P0} ({D.U[0]}) W{n} C = true := by decide +kernel\n\n'
        o += (f'theorem e_{n} : 1 / 2 ^ 126 + (({D.X} : ℕ) : ℚ) ^ W{n}.length / (W{n}.length + 1).factorial * 3 ^ {D.X} * '
              f'(({D.X} : ℕ) : ℚ) +\n    (({D.X} : ℕ) : ℚ) ^ W{n}.length * (({D.X} : ℕ) : ℚ) * W{n}.length / 2 ^ {P0} ≤ '
              '(1 / 2 ^ 125 : ℚ) := by decide +kernel\n\n')
    for D, sg, s, N, E in ((Hn, -1, 8, nn, En), (Hp, 1, 10, npp, Ep)):
        n = D.lean
        o += f'def P{n} : List ℤ :=\n{lr.ints(D.U)}\n\n'
        o += f'def {n} : Ser := ⟨0, {D.P}, P{n}, {D.X}, 1 / 2 ^ {D.e.denominator.bit_length() - 1}⟩\n\n'
        o += lr.cells(f'r_{n}', f'hRes ({sg}) {D.P} P{n}', s, N, E, f'hResOK ({sg}) {D.P} P{n} {s} {N} {E}', 'hResOK')
    x0 = 1 / XP
    Y = int(mp.nint(mp.ei(lr.mq(x0)) * mp.mpf(2) ** 130))
    o += f'theorem s_Hp : startOK Di {Hp.P} PHp ({XP}) ({Y} / 2 ^ 130) (1 / 2 ^ 72) = true := by decide +kernel\n\n'
    o += f'''theorem hC : |cR - C / 2 ^ {P0}| ≤ ((1 / 2 ^ 126 : ℚ) : ℝ) := cROK_spec c_ok

/-- The series of `E₁`, of `Ei`, and the two of large `x`. -/
theorem d1_spec : LogFn (serR (-1)) D1 := ser_spec (.inr rfl) w_D1 hC (by norm_num) e_D1

theorem di_spec : LogFn (serR 1) Di := ser_spec (.inl rfl) w_Di hC (by norm_num) e_Di

theorem di_ei : LogFn expintR Di := fun x h0 hx => by rw [← serR_ei h0]; exact di_spec x h0 hx

theorem d1_e1 : LogFn Mathri.Special.ExpintE1.expintE1R D1 := fun x h0 hx => by rw [← serR_e1 h0]; exact d1_spec x h0 hx

theorem hn_spec : LogFn (hR (-1)) Hn := hneg_spec r_Hn (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hp_spec : LogFn (hR 1) Hp :=
  hpos_spec di_ei r_Hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s_Hp

end {NS}.Cert.Ser
'''
    put(f'{DIR}/Cert/Ser.lean', o)
    # the rows
    PER = 8
    files = []
    worst = {}
    for n in range(-(-len(rows) // PER)):
        js = range(n * PER, min(len(rows), n * PER + PER))
        o = lr.HEAD % (GEN, f'The checks of the rows {js[0]} to {js[-1]} of the table of the binary64 `expint`.',
                       f'public import Mathri.Special.F64.LogCell\npublic import {NS}.Data\npublic import {NS}.Cert.Ser',
                       f'{NS}.Cert.Rows{n}')
        o += f'open Mathri.Erf Mathri.Special.F64.LogRow {NS} {NS}.Cert.Ser\n\nset_option maxRecDepth 100000\n\n'
        for j in js:
            r = rows[j]
            c = r.cert()
            o += f'def C{j} : RowCert := {c}\n\n'
            W = f'(rowW Data.T (rowS {j}) (rowS {j}))'
            wc = f'(rwAt Data.T (rowS {j}) 12)'
            ends = f'0x{r.w[0]:016x} 0x{r.w[1]:016x}'
            if r.zero:
                m = r.slope()
                k0, zs = r.zeros(m)
                print('zero row', j, 'slope', m / 1024, 'k0', k0)
                o += f'theorem ok{j} : zrowOK {r.D.lean} {W} {wc}\n    {ends} C{j} {m} {k0} = true := by decide +kernel\n\n'
                o += '/-- The bounds of the rounding errors for each binade. -/\n'
                o += f'def zs{j} : List (ℕ × ℕ) :=\n  [' + ',\n    '.join(f'({a}, {b})' for a, b in zs) + ']\n\n'
                o += (f'theorem zok{j} : ∀ i < {len(zs)}, zeroOK {r.D.lean} {W} C{j} {m} ({k0} + i)\n    '
                      f'(zs{j}.getD i (0, 0)).1 (zs{j}.getD i (0, 0)).2 = true := by decide +kernel\n\n')
            else:
                key = r.D.lean
                if key in ('D1', 'Di'):
                    assert 2 ** 54 * r.E <= r.lo, (j, r.rel())
                    o += f'theorem ok{j} : cellOK {key} {W} {wc}\n    {ends} C{j} = true := by decide +kernel\n\n'
                else:
                    assert 2 ** 57 * r.E <= 5 * r.lo and r.Lm <= 2 ** 247 and r.lo >= 3 * 2 ** 98 and r.hi <= Q(5, 4), (j, r.rel(), float(r.hi))
                    o += f'theorem ok{j} : farOK {key} {W} {wc}\n    {ends} C{j} = true := by decide +kernel\n\n'
                worst[key] = max(worst.get(key, -99), r.rel())
        o += f'end {NS}.Cert.Rows{n}\n'
        put(f'{DIR}/Cert/Rows{n}.lean', o)
        files.append(n)
    print('worst rows:', {k: round(v, 2) for k, v in worst.items()})
    # the numbers next to the zero
    r = rows[z0]
    x0 = r.ws[12] - 3
    res = {b: [word(float(lr.kernel(b, r.ws, Q(dq(x0 + n)) - r.c)[0])) for n in range(7)] for b in (True, False)}
    Y = [int(mp.nint(mp.ei(lr.mq(dq(x0 + n))) * mp.mpf(2) ** 130)) for n in range(7)]
    for b in res:
        for n in range(7):
            err = abs(dq(res[b][n]) - Q(Y[n], 2 ** 130)) / abs(Q(Y[n], 2 ** 130)) * 2 ** 53
            assert err < Q(99, 100), (b, n, float(err))
    print('next to the zero: worst error', max(float(abs(dq(res[b][n]) - Q(Y[n], 2 ** 130)) / abs(Q(Y[n], 2 ** 130)) * 2 ** 53)
                                              for b in res for n in range(7)))
    o = lr.HEAD % (GEN, 'The binary64 `expint` on the 7 numbers next to its zero, computed by the kernel, with FMA (`resT`) and without.',
                   f'public import Mathri.Special.F64.LogCell\npublic import {NS}.Data\npublic import {NS}.Cert.Ser', f'{NS}.Cert.Pts')
    o += f'open Mathri.Erf Mathri.Special.F64.LogRow {NS} {NS}.Cert.Ser FloatLib.Floats\n\nset_option maxRecDepth 100000\n\n'
    for nm, b in (('T', True), ('F', False)):
        o += f'def res{nm} : List ℕ := [' + ',\n  '.join(f'0x{w:016x}' for w in res[b]) + ']\n\n'
    o += f'/-- `Ei·2^130`. -/\ndef ys : List ℤ :=\n{lr.ints(Y)}\n\n'
    for nm, b in (('T', 'true'), ('F', 'false')):
        o += (f'theorem run{nm} : ∀ n < 7, ExecFloat.Binary.toNatBits (dirF {b} Data.T (rowS {z0})\n    '
              f'(ExecFloat.Binary.ofNatBits (rwAt Data.T (rowS {z0}) 12 - 3 + n))) = res{nm}.getD n 0 := by decide +kernel\n\n')
        o += (f'theorem ok{nm} : ∀ n < 7, ptOK Di (rwAt Data.T (rowS {z0}) 12 - 3 + n) (res{nm}.getD n 0) '
              '(ys.getD n 0) = true := by decide +kernel\n\n')
    o += f'end {NS}.Cert.Pts\n'
    put(f'{DIR}/Cert/Pts.lean', o)
    # all the rows together
    o = lr.HEAD % (GEN, 'The checks of all the rows of the table of the binary64 `expint`, and the bounds of the functions for large `x`.',
                   ''.join(f'import {NS}.Cert.Rows{n}\n' for n in files) +
                   f'public import Mathri.Special.F64.LogCell\npublic import {NS}.Shift\npublic import {NS}.Data\npublic import {NS}.Cert.Ser',
                   f'{NS}.Cert.All')
    o += f'open Mathri.Erf Mathri.Poly Mathri.Special.F64.LogRow {NS} {NS}.Cert.Ser\n\nset_option maxRecDepth 100000\n\n'
    o += 'set_option exponentiation.threshold 2000\n\n'
    o += BND
    for D, X, s, N, nm in ((Hn, XN, 6, 9, 'n'), (Hp, XP, 7, 9, 'p')):
        E = lr.sup_p(s, N, D.U)
        assert Q(E, 2 ** D.P) + D.e <= 2
        n = f'H{nm}'
        o += f'private theorem {n}_sup : supP {s} {N} {n}.U {E} = true := by decide +kernel\n\n'
        o += (f'private theorem {n}_num : {n}.lam = 0 ∧ {n}.X = {X} ∧ {n}.X ≤ (2 * {N} : ℕ) / 2 ^ {s} ∧ (({E} : ℕ) : ℚ) / 2 ^ {n}.P + {n}.e ≤ 2 := by\n'
              '  decide +kernel\n\n')
        o += (f'/-- The function for large `x` is below 2. -/\ntheorem h{nm}_bnd {{w : ℝ}} (h0 : 0 < w) (h1 : w ≤ (({X} : ℚ) : ℝ)) : '
              f'|hR ({D.sg}) w| ≤ 2 :=\n  bnd (D := {n}) h{nm}_spec {n}_num.1 {n}_sup {n}_num.2.2.1 {n}_num.2.2.2 h0 (by rw [{n}_num.2.1]; exact h1)\n\n')
    for nm, D, a, m, doc in (('e1', 'D1', 0, 64, 'The rows of `E₁`.'), ('ei', 'Di', 64, 80, 'The rows of `Ei`, but for that of its zero.')):
        skip = z0 - a if nm == 'ei' else None
        o += (f'/-- {doc} -/\ntheorem {nm}_rows : ∀ j < {m}, ' + (f'j ≠ {skip} → ' if skip is not None else '') +
              f'∃ C, cellOK {D} (rowW Data.T (rowS ({a} + j)) (rowS ({a} + j))) (rwAt Data.T (rowS ({a} + j)) 12)\n    '
              '((0x3fd0 + j) * 2 ^ 48) ((0x3fd0 + j + 1) * 2 ^ 48) C = true\n')
        for j in range(m):
            if j == skip:
                o += f'  | {j}, _, h => absurd rfl h\n'
            else:
                o += f'  | {j}, _{", _" if skip is not None else ""} => ⟨_, Rows{(a + j) // PER}.ok{a + j}⟩\n'
        o += f'  | _ + {m}, h{", _" if skip is not None else ""} => absurd h (by omega)\n\n'
    for nm, D, a, n in (('n', 'Hn', 144, 6), ('p', 'Hp', 161, 7)):
        o += (f'/-- The rows for large `x`, `σ = {"-1" if nm == "n" else "1"}`. -/\ntheorem h{nm}_rows : ∀ k < 17, ∃ w0 w1 C, '
              f'farOK {D} (rowW Data.T (rowS ({a} + k)) (rowS ({a} + k))) (rwAt Data.T (rowS ({a} + k)) 12) w0 w1 C = true ∧\n'
              f'    dq w0 ≤ max 0 ((k : ℚ) / 2 ^ {n} - 1 / 2 ^ {n + 1}) ∧ k / 2 ^ {n} + 1 / 2 ^ {n + 1} ≤ dq w1\n')
        for k in range(17):
            o += f'  | {k}, _ => ⟨_, _, _, Rows{(a + k) // PER}.ok{a + k}, by decide +kernel⟩\n'
        o += '  | _ + 17, h => absurd h (by omega)\n\n'
    o += f'end {NS}.Cert.All\n'
    put(f'{DIR}/Cert/All.lean', o)


main()
