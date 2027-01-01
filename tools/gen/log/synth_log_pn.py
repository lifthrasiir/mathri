#!/usr/bin/env python3
"""Write `Mathri/Log2/F64/P<N>/Data.lean` for `N` in `3`, `26`: the data of the binary64 `log2_pN`
and `log_pN` (`Mathri.Log2.F64.PnFn`), and the kernel's checks of it (`LR64Inst`).

For each base `b` (`2` and `e`, with `L = log b`):

* for `i = 0..127`, on the intervals `[zlo, zhi)` of the binary64 `log2` (`OFF + i·2^45`): on
  `i = 76`, around `1`, `R[i] = 1` and `T[i] = 0`; elsewhere `R[i]`, the multiple of `2^-28` nearest
  to `2/(zlo + zhi)`, and `T[i]`, the binary64 value nearest to `-log R[i] / L`;
* `C = RN(log_b 2)`; `C0 = RN(1/L)` (`1` in base `e`, where `a = s + w`);
* `C1 …` fit to `log(1 + w)/(L·w)` on `[-1/255, 1/255]`, as in `tools/gen/log/synth_log_p1.py`: five
  coefficients for `p3` (`Mathri.Log2.F64.P3.Kernel`), two for `p26` (`…P26.Kernel`).

Lean checks the tables and constants by `decide`, the polynomial by `interval` against the series
of `log(1 + w)/(L·w)` (`Mathri.Log2.lrPoly`).

    python tools/gen/log/synth_log_pn.py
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

W = F(1, 255)
J1 = [76]

# tier: (number of coefficients after C0, series degree N, interval settings, LRQ constructor)
TIERS = {
    3: dict(m=5, N=8, q='lrq5', ok='q5OK', interval='(precision := 128) (degree := 40) (depth := 20)'),
    26: dict(m=2, N=5, q='lrq2', ok='q2OK', interval='(precision := 128) (degree := 40) (depth := 16)'),
}


def tables(b2: bool):
    L = S.base_L(b2)
    R, T = [], []
    for i in range(128):
        zlo, zhi = F(S.dval(S.OFF64 + i * S.STEP64)), F(S.dval(S.OFF64 + (i + 1) * S.STEP64))
        assert F(7, 10) <= zlo and zhi <= F(141, 100), i
        if i in J1:
            assert 1 - F(1, 380) <= zlo and zhi <= 1 + F(1, 380), i
            R.append(1.0); T.append(0.0)
            continue
        r = F(round(2 / (zlo + zhi) * 2 ** 28), 2 ** 28)
        assert 0 < r <= F(3, 2)
        assert abs(zlo * r - 1) <= F(1, 256) and abs(zhi * r - 1) <= F(1, 256), i
        assert zhi <= 1 - F(1, 385) or 1 + F(1, 385) <= zlo, i
        lam = -mp.log(mp.mpf(r.numerator) / r.denominator) / L
        t = float(lam)
        assert abs(F(t)) <= F(52, 100)
        assert abs(t - lam) <= abs(t) * mp.mpf(2) ** -53 + mp.mpf(2) ** -95
        R.append(float(r)); T.append(t)
    return R, T


def rup(x, k=1000):
    """A simple rational at least `x` (an mpf), within a factor `1 + 1/k`."""
    e = int(mp.floor(mp.log(x, 2)))
    den = 2 ** (-e) * k if e < 0 else k
    return F(int(mp.ceil(x * den)) + 1, den)


def words(tier, name, b2):
    t = TIERS[tier]
    R, T = tables(b2)
    c = 1.0 if b2 else S.rnd(mp.log(2))
    cs = S.coefficients(b2, -W, W, deg=t['m'] + 1)
    if not b2:
        assert cs[0] == 1.0
    e = S.poly_err(cs, b2, -W, W)
    eps = rup(e * mp.mpf(1.03))
    Lf = 0.6932 if b2 else 1
    tail = F(1, 255 ** t['N']) / (F(254, 255) * F(69, 100))
    phi = rup(mp.mpf(eps.numerator) / eps.denominator + mp.mpf(tail.numerator) / tail.denominator)
    acc = F(64, 10) + F(151, 100) * phi * 2 ** 53 * F(Lf)
    print(f'{name} p{tier}: |P - log(1+w)/(L·w)| <= 2^{float(mp.log(e, 2)):.2f}, '
          f'bound {float(acc):.3f} ulp', file=sys.stderr)
    assert acc <= 2 ** tier
    bnd = [F(3, 2), F(3, 4), F(1, 2), F(3, 8), F(3, 10), F(1, 4)]
    assert all(abs(F(x)) <= m for x, m in zip(cs, bnd))
    cw = ' '.join(f'0x{S.word(x):016x}' for x in cs[1:])
    crat = ' '.join(S.rat(x) for x in cs[1:])
    b = 'true' if b2 else 'false'
    simp = 'baseL, ↓reduceIte' if b2 else 'baseL, Bool.false_eq_true, ↓reduceIte'
    data = f'''def {name} : LR64Words where
  wC := 0x{S.word(c):016x}
  c0 := 0x{S.word(cs[0]):016x}
  addA := {'false' if b2 else 'true'}
  R := [
{S.lean_list(R)}]
  T := [
{S.lean_list(T)}]

theorem ok{name[1:]} : {t['ok']} {cw}
    {crat} = true := by decide +kernel

/-- The polynomial `q`. -/
def Q{name[1:]} : LRQ := {t['q']} {cw}
  {crat} ok{name[1:]}
'''
    lst = ', '.join(S.rat(x) for x in cs)
    inst = f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem inst{name[1:]} : LR64Inst {b} {name} Q{name[1:]} {S.rat(c)} {S.rat(cs[0])}
    {S.rat(float(phi)) if F(float(phi)) == phi else f'({phi.numerator} / {phi.denominator} : ℚ)'} {tier} where
  dec := by decide +kernel
  base := by decide +kernel
  tab := by decide +kernel
  φb := by norm_num
  poly := lrPoly (cs := [{lst}]) (N := {t['N']}) (ε := {eps.numerator} / {eps.denominator})
    (by
      simp only [List.map_cons, List.map_nil, logCoefs, subCoefs, hornR, {simp}]
      norm_num
      intro w hw1 hw2
      interval {t['interval']})
    (by norm_num)
  acc := by norm_num [baseLUp]
'''
    return data, inst


def main():
    for tier in TIERS:
        d2, i2 = words(tier, 'P2', True)
        dE, iE = words(tier, 'PE', False)
        kern = f'Mathri.Log2.F64.P{tier}.Kernel'
        out = f'''/-
Generated by `tools/gen/log/synth_log_pn.py`; do not edit.

The data of the binary64 `log2_p{tier}` (`P2`) and `log_p{tier}` (`PE`) (`Mathri.Log2.F64.PnFn`),
and the kernel's checks of it against the obligations of `Mathri.Log2.LR64Inst` (`inst2`, `instE`).
-/
import {kern}
import Mathri.Log2.F64.PnCore
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.Log2.F64.P{tier}.Data

open Mathri.Log2 Mathri.F64

{d2}
{dE}
{i2}
{iE}
end Mathri.Log2.F64.P{tier}.Data
'''
        path = os.path.join(ROOT, 'Mathri', 'Log2', 'F64', f'P{tier}', 'Data.lean')
        with open(path, 'w', encoding='utf-8', newline='\n') as f:
            f.write(as_module(out, private_imports=r'FloatLib\.Tactic\..*'))


if __name__ == '__main__':
    main()
