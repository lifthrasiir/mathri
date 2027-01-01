#!/usr/bin/env python3
"""Write the data of the lower tiers of the binary64 logarithms (`Mathri.Log.F64.PnKer`), for each base
`b` (`e`, `2`, `10`; `L = log b`), and the kernel's checks of it against `Mathri.Log.LNInst`:

* `Mathri/<F>/F64/PnTab.lean`, for `i = 0..511` on the intervals `[zlo, zhi)` = `OFF9 + i·2^43` of `z`:
  `R[i]`, a multiple of `2^-27` near `1/z` for which `-log_b R[i]` is within `2^-61` of itself of a
  binary64, `T[i]`; `R = 1` and `T = 0` on `i = 306`, around `1`;
* `Mathri/<F>/F64/P2/Data.lean` and `…/P20/Data.lean`: `C = RN(log_b 2)`, `C0 = RN(1/L)` (`1` in base
  `e`, where `a = s + w`), and `C1 …` fit to `log(1 + w)/(L·w)` on `[-1/1000, 1/1000]`: four
  coefficients for `p2`, two for `p20`;
* `Mathri/<F>/F64/NoFma/PnTab.lean`, for the variants without FMA (`Mathri.Log.F64.NoFma.PnFn`), on the
  same intervals: `C[i]`, a multiple of `2^-27` near the middle for which `log_b C[i]` is within `2^-61`
  of itself of a binary64, `T[i]`, and `R[i] = RN(1/C[i])`;
* `Mathri/<F>/F64/NoFma/PnData.lean`: the instances `inst3` and `inst20` without FMA, with the
  coefficients of `p2` and `p20`.

    .venv/bin/python3 tools/gen/log/synth_log64_pn.py
"""
import os
import sys
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module
import synth_log_p1 as S

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.dps = 60

OFF9 = 0x3fe66c0000000000
STEP9 = 1 << 43
ONE = 306
W = F(1, 1000)

# family: (L, Llo, Lhi as Lean terms, membership of L)
BASES = {
    'Log': (mp.mpf(1), '1', '1', 'by norm_num', '1'),
    'Log2': (mp.log(2), 'Mathri.Real.ln2Lo', 'Mathri.Real.ln2Hi', 'Mathri.Real.ln2_mem', '(Real.log 2)'),
    'Log10': (mp.log(10), 'Mathri.Exp10m1.ln10Lo', 'Mathri.Exp10m1.ln10Hi', 'Mathri.Exp10m1.ln10_mem',
              '(Real.log 10)'),
}
# tier: (number of coefficients after C0, series degree N, check, LRQ constructor)
TIERS = {2: (4, 7, 'q4OK', 'lrq4'), 20: (2, 5, 'q2OK', 'lrq2')}


def frac(x) -> F:
    return F(x)


def tables(L):
    R, T = [], []
    for i in range(512):
        zlo, zhi = F(S.dval(OFF9 + i * STEP9)), F(S.dval(OFF9 + (i + 1) * STEP9))
        if i == ONE:
            assert zlo < 1 < zhi
            R.append(1.0); T.append(0.0)
            continue
        mid = round(2 / (zlo + zhi) * 2 ** 27)
        best = None
        for d in range(0, 4000):
            for n in ((mid + d, mid - d) if d else (mid,)):
                r = F(n, 2 ** 27)
                m = max(abs(zlo * r - 1), abs(zhi * r - 1))
                near = (m <= F(101, 100) * (1 - zhi)) if zhi <= 1 else m * zlo <= F(101, 100) * (zlo - 1)
                if m > F(1, 1010) or not near or r == 1:
                    continue
                lam = -mp.log(mp.mpf(r.numerator) / r.denominator) / L
                t = float(lam)
                if abs((mp.mpf(t) - lam) * L) <= abs(t) * mp.mpf(2) ** -61 * mp.mpf(0.999):
                    best = (float(r), t)
                    break
            if best:
                break
        assert best, i
        R.append(best[0]); T.append(best[1])
    return R, T


def tables_nofma(L):
    R, C, T = [], [], []
    for i in range(512):
        zlo, zhi = F(S.dval(OFF9 + i * STEP9)), F(S.dval(OFF9 + (i + 1) * STEP9))
        if i == ONE:
            R.append(1.0); C.append(1.0); T.append(0.0)
            continue
        mid = round((zlo + zhi) / 2 * 2 ** 27)
        best = None
        for d in range(0, 4000):
            for n in ((mid + d, mid - d) if d else (mid,)):
                c = F(n, 2 ** 27)
                m = max(abs(zlo / c - 1), abs(zhi / c - 1))
                near = (m <= F(101, 100) * (1 - zhi)) if zhi <= 1 else m * zlo <= F(101, 100) * (zlo - 1)
                if m > F(1, 1010) or not near or c == 1:
                    continue
                lam = mp.log(mp.mpf(c.numerator) / c.denominator) / L
                t = float(lam)
                if abs((mp.mpf(t) - lam) * L) <= abs(t) * mp.mpf(2) ** -61 * mp.mpf(0.99):
                    best = (float(1 / c), float(c), t)
                    break
            if best:
                break
        assert best, i
        R.append(best[0]); C.append(best[1]); T.append(best[2])
    return R, C, T


def coefficients(L, m):
    n = 400
    xs = [mp.mpf(1) / 1000 * mp.cos(mp.pi * (i + 0.5) / n) for i in range(n)]
    cs = [S.rnd(1 / L)]
    for k in range(1, m + 1):
        M = mp.matrix(n, m + 1 - k); v = mp.matrix(n, 1)
        for i, w in enumerate(xs):
            for j in range(m + 1 - k):
                M[i, j] = (w * 1000) ** (k + j)
            v[i] = mp.log1p(w) / (L * w) - sum(mp.mpf(c) * w ** j for j, c in enumerate(cs))
        sol = mp.lu_solve(M.T * M, M.T * v)
        cs.append(S.rnd(sol[0] * mp.mpf(1000) ** k))
    return cs


def poly_err(cs, L):
    e = mp.mpf(0)
    for i in range(2001):
        w = (mp.mpf(i) / 1000 - 1) / 1000
        if w == 0:
            continue
        p = mp.mpf(0)
        for c in reversed(cs):
            p = p * w + c
        e = max(e, abs(p - mp.log1p(w) / (L * w)))
    return e


def rup(x, k=1000):
    e = int(mp.floor(mp.log(x, 2)))
    den = 2 ** (-e) * k if e < 0 else k
    return F(int(mp.ceil(x * den)) + 1, den)


def write(path, out, **kw):
    path = os.path.join(ROOT, 'Mathri', *path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out, **kw))


def main():
    for fam, (L, lo, hi, mem, Ls) in BASES.items():
        R, T = tables(L)
        fn = fam.lower()
        write([fam, 'F64', 'PnTab.lean'], f'''/-
Generated by `tools/gen/log/synth_log64_pn.py`; do not edit.

The table of the lower tiers of the binary64 `{fn}` (`Mathri.Log.F64.PnKer`), and the kernel's check
of it (`Mathri.Log.lnTabOK`).
-/
import Mathri.Log.F64.PnKer
import Mathri.Real.Exp2
import Mathri.Exp10m1.Real

namespace Mathri.{fam}.F64.PnTab

open Mathri.Log Mathri.Log2 Mathri.F64

def R : List (BitVec 64) := [
{S.lean_list(R)}]

def T : List (BitVec 64) := [
{S.lean_list(T)}]

set_option maxRecDepth 100000 in
theorem ok : lnTabOK {lo} {hi} R T = true := by decide +kernel

end Mathri.{fam}.F64.PnTab
''')
        addA = fam == 'Log'
        c = S.rnd(mp.log(2) / L)
        Lhi = float(L) + 1e-15
        nofma = {}
        for tier, (m, N, okn, q) in TIERS.items():
            cs = coefficients(L, m)
            e = poly_err(cs, L)
            eps = rup(e * mp.mpf(1.01))
            phi = rup(mp.mpf(eps.numerator) / eps.denominator +
                      mp.mpf(1) / (mp.mpf(1000) ** N * mp.mpf(0.999) * mp.mpf(0.69)))
            a1 = 3.1 + 1.02 * float(phi) * Lhi * 2 ** 53
            a2 = 3.9 + float(phi) * Lhi / 100 * 2 ** 53
            print(f'{fn}_p{tier}: |P - log(1+w)/(L·w)| <= 2^{float(mp.log(e, 2)):.2f}, bounds {a1:.4f}, '
                  f'{a2:.4f} of 2^{tier} ulp', file=sys.stderr)
            assert max(a1, a2) <= 2 ** tier
            assert max(5.4 + 1.02 * float(phi) * Lhi * 2 ** 53,
                       6.1 + float(phi) * Lhi / 100 * 2 ** 53) <= 2 ** (3 if tier == 2 else tier)
            nofma[tier] = (q, cs, phi)
            cw = ' '.join(f'0x{S.word(x):016x}' for x in cs[1:])
            crat = ' '.join(S.rat(x) for x in cs[1:])
            lst = ', '.join(S.rat(x) for x in cs)
            deg = {2: 20, 20: 16}[tier]
            write([fam, 'F64', f'P{tier}', 'Data.lean'], f'''/-
Generated by `tools/gen/log/synth_log64_pn.py`; do not edit.

The constants of the binary64 `{fn}_p{tier}` (`Mathri.Log.F64.PnKer`), and the kernel's checks of them
against the obligations of `Mathri.Log.LNInst` (`inst`) and at `x = 1` (`one`).
-/
import Mathri.Log.F64.PnPoly
import Mathri.{fam}.F64.PnTab
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.{fam}.F64.P{tier}.Data

open Mathri.Log Mathri.Log2 Mathri.F64

def P : LR64Words where
  wC := 0x{S.word(c):016x}
  c0 := 0x{S.word(cs[0]):016x}
  addA := {'true' if addA else 'false'}
  R := PnTab.R
  T := PnTab.T

theorem ok : {okn} {cw}
    {crat} = true := by decide +kernel

/-- The polynomial `q`. -/
def Q : LRQ := {q} {cw}
  {crat} ok

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem fit : ∀ w ∈ Set.Icc (-(1 / 1000) : ℝ) (1 / 1000),
    |hornR (subCoefs (([{lst}] : List ℚ).map (fun q : ℚ => (q : ℝ)))
      (logCoefs {Ls} 0 {N})) w| ≤ ({eps.numerator} / {eps.denominator} : ℝ) := by
  simp only [logCoefs, subCoefs, hornR, List.map_cons, List.map_nil]
  norm_num [-Set.mem_Icc]
  interval (precision := 128) (degree := 40) (depth := {deg})

theorem inst : LNInst P Q {Ls} {lo} {hi} {S.rat(c)} {S.rat(cs[0])}
    ({phi.numerator} / {phi.denominator} : ℚ) {tier} where
  hL := {mem}
  dec := by decide +kernel
  base := by decide +kernel
  tab := PnTab.ok
  poly := lnPoly (by {'norm_num' if addA else ('linarith only [Mathri.Exp10m1.ln10_gt]' if fam == 'Log10' else 'linarith only [Real.log_two_gt_d9]')}) fit (by norm_num)

theorem one : lnOneOK P Q = true := by decide +kernel

end Mathri.{fam}.F64.P{tier}.Data
''', private_imports=r'FloatLib\.Tactic\..*')

        R, C, T = tables_nofma(L)
        write([fam, 'F64', 'NoFma', 'PnTab.lean'], f'''/-
Generated by `tools/gen/log/synth_log64_pn.py`; do not edit.

The table of the lower tiers of the binary64 `{fn}` without FMA (`Mathri.Log.F64.NoFma.PnKer`), and the
kernel's check of it (`Mathri.Log.lnTabOKN`).
-/
import Mathri.Log.F64.NoFma.PnKer
import Mathri.Real.Exp2
import Mathri.Exp10m1.Real

namespace Mathri.{fam}.F64.NoFma.PnTab

open Mathri.Log Mathri.Log2 Mathri.F64

def R : List (BitVec 64) := [
{S.lean_list(R)}]

def C : List (BitVec 64) := [
{S.lean_list(C)}]

def T : List (BitVec 64) := [
{S.lean_list(T)}]

set_option maxRecDepth 100000 in
theorem ok : lnTabOKN {lo} {hi} R C T = true := by decide +kernel

end Mathri.{fam}.F64.NoFma.PnTab
''')
        body = ''
        for tier, (q, cs, phi) in nofma.items():
            p = 3 if tier == 2 else tier
            cw = ' '.join(f'0x{S.word(x):016x}' for x in cs[1:])
            crat = ' '.join(S.rat(x) for x in cs[1:])
            body += f'''
/-- The polynomial `q` of `p{p}`, with the coefficients of `p{tier}` with FMA. -/
def Q{p} : LRQ := {q}n {cw}
  {crat} P{tier}.Data.ok

theorem inst{p} : LNInstN P PnTab.C Q{p} {Ls} {lo} {hi} {S.rat(c)} {S.rat(cs[0])}
    ({phi.numerator} / {phi.denominator} : ℚ) {p} where
  hL := {mem}
  dec := by decide +kernel
  base := by decide +kernel
  tab := PnTab.ok
  poly := P{tier}.Data.inst.poly

theorem one{p} : lnOneOKN P PnTab.C Q{p} = true := by decide +kernel
'''
        write([fam, 'F64', 'NoFma', 'PnData.lean'], f'''/-
Generated by `tools/gen/log/synth_log64_pn.py`; do not edit.

The instances of `Mathri.Log.LNInstN` of the binary64 `{fn}_p3` and `{fn}_p20` without FMA.
-/
import Mathri.Log.F64.NoFma.PnPoly
import Mathri.Log2.F64.P26.NoFma.Kernel
import Mathri.{fam}.F64.NoFma.PnTab
import Mathri.{fam}.F64.P2.Data
import Mathri.{fam}.F64.P20.Data

namespace Mathri.{fam}.F64.NoFma.PnData

open Mathri.Log Mathri.Log2 Mathri.F64

def P : LR64Words where
  wC := 0x{S.word(c):016x}
  c0 := 0x{S.word(S.rnd(1 / L)):016x}
  addA := {'true' if addA else 'false'}
  R := PnTab.R
  T := PnTab.T
{body}
end Mathri.{fam}.F64.NoFma.PnData
''')


if __name__ == '__main__':
    main()
