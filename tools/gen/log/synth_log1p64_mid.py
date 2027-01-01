#!/usr/bin/env python3
"""The data of the binary64 `log1p`, `log2p1` and `log10p1` on the kernel of the fast paths of the
correctly rounded logarithms (`Mathri.Log1p.F64.DDFn`, `Mathri.Log1p.F64.DDMid`), on the tables of
`log`, `log2` and `log10` (`tools/gen/log/synth_log64_fast.py`):

* `D`: the words of `cr`, `p0` and `in`: the fast path's of the base, with the constant `cE` of the test
  for the part of the error in `v²` that `T` adds (`κ`); `DN` and `W`, the same without FMA: a larger `cE`,
  and `1/L` in two words, the head of 26 bits;
* `Q4`, `Q3`: the words of `p4` and `p12`, with a quartic and a cubic in place of the quintic: the
  interpolation of `(log(1 + v) - v)/(v²·log b)` at the Chebyshev nodes of `|v| ≤ 23/4000`.

Writes `Mathri/{Log1p,Log2p1,Log10p1}/F64/DDData.lean`, whose checks Lean's kernel and `interval` do again.

    .venv/bin/python tools/gen/log/synth_log1p64_mid.py
"""
import os
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module
from synth_log64_fast import ROOT, rat, word

mp.mp.dps = 60
A = F(23, 4000)
BASES = {
    'Log1p': dict(L=lambda: mp.mpf(1), log='Log', lean='1', e=True, kappa=F(101, 100), cE=F(41, 8), cN=F(45, 8),
                  base='natural logarithm', lo='0x3e50000000000000'),
    'Log2p1': dict(L=lambda: mp.log(2), log='Log2', lean='(Real.log 2)', e=False, kappa=F(1458, 1000),
                   cE=F(29, 4), cN=F(65, 8), base='base 2', lo='0x3e80000000000000'),
    'Log10p1': dict(L=lambda: mp.log(10), log='Log10', lean='(Real.log 10)', e=False,
                    kappa=F(439, 1000), cE=F(9, 4), cN=F(5, 2), base='base 10', lo='0x3e80000000000000')}


def rest(v, L):
    """(log(1 + v) - v)/(v²·L), by its series."""
    return sum((-1) ** (k + 1) * mp.mpf(v) ** (k - 2) / k for k in range(2, 26)) / L


def fit(deg, L):
    """The coefficients and a bound φ0 of the error, in units of 2^-53."""
    n = deg + 1
    a = mp.mpf(A.numerator) / A.denominator
    xs = [a * mp.cos(mp.pi * (2 * i + 1) / (2 * n)) for i in range(n)]
    M = mp.matrix(n, n)
    b = mp.matrix(n, 1)
    for i, x in enumerate(xs):
        for j in range(n):
            M[i, j] = x ** j
        b[i] = rest(x, L)
    cs = [float(t) for t in mp.lu_solve(M, b)]
    err = max(abs(sum(mp.mpf(c) * x ** j for j, c in enumerate(cs)) - rest(x, L))
              for x in (a * (mp.mpf(k) / 1000 - 1) for k in range(2001)))
    return cs, int(mp.ceil(err * 2 ** 53 * mp.mpf('1.005')))


def two(L):
    """`1/L` as `m·2^-g + c2`, `m` of 26 bits."""
    c = 1 / L
    g = 26 - int(mp.floor(mp.log(c, 2))) - 1
    m = int(mp.floor(c * mp.mpf(2) ** g))
    return m, g, F(m, 2 ** g), F(float(c - mp.mpf(m) / mp.mpf(2) ** g))


def mid_inst(name, sfx, q4, L, beta, n):
    q = 'true' if q4 else 'false'
    return f'''theorem inst{name}{sfx} : DmInst BASE_E {q} {name} {L} 0x3e50000000000000#64 {beta} {n} where
  base := BASE_H
  lo_le := by decide
  lo_lt := by decide
  inst := ⟨_, _, _, _, _, _, _, _, _, _, _, _, 96 / 100 * 2 ^ {n} - 51 / 10 - {beta},
    ⟨FastData.tab.hL, FastData.tab.dec, FastData.tab.base, FastData.tab.tab⟩, poly{name},
    BASE_C, BASE_P, by norm_num⟩
'''


def poly(name, q4, cs, phi, b, L, e):
    qs = [F(c) for c in cs] + [F(0)] * (6 - len(cs))
    words = ', '.join(f'p{i} := 0x{word(float(q)):016x}' for i, q in enumerate(qs[:5]))
    coefs = ', '.join(f'((({rat(q)}) : ℚ) : ℝ)' for q in qs)
    n = 4 if q4 else 12
    return f'''
/-- The words of `p{n}`. -/
def {name} : LFWords :=
  {{ FastData.P with {words} }}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem fit{name} : ∀ v ∈ Set.Icc (-(23 / 4000) : ℝ) (23 / 4000),
    |hornR (subCoefs [{coefs}]
      (logCoefs {L} 1 9)) v| ≤ ({phi} : ℝ) / 2 ^ 53 := by
  simp only [logCoefs, subCoefs, hornR, List.map_cons, List.map_nil]
  norm_num [-Set.mem_Icc]
  interval (precision := 128) (degree := 40) (depth := 20)

theorem poly{name} : DMPoly {'true' if q4 else 'false'} {name} (lfG {L}) {phi + 1}
    ({rat(qs[0])}) ({rat(qs[1])}) ({rat(qs[2])})
    ({rat(qs[3])}) ({rat(qs[4])}) where
  dec := by decide +kernel
  bnd := by decide +kernel
  cub := by {'decide' if q4 else 'intro _; rfl'}
  poly := fun v hv => by
    have h := lfPoly_of ({b}) fit{name} (φ := {phi + 1}) (by norm_num) v hv
    push_cast at h ⊢
    exact h

/-- **The instance of `p{n}`.** -/
{mid_inst(name, '', q4, L, 1, n)}''' + ('' if e else f'''
/-- **The instance without FMA**, of `p{5 if q4 else 12}`: the product `v·C0h` rounds. -/
{mid_inst(name, 'N', q4, L, 4, 5 if q4 else 12)}''')


def main(fam):
    p = BASES[fam]
    L = p['L']()
    e = p['e']
    lower = {'Log1p': 'by norm_num', 'Log2p1': 'by linarith only [Mathri.Real.log2_gt]',
             'Log10p1': 'by linarith only [Mathri.Exp10m1.ln10_gt]'}[fam]
    upper = {'Log1p': 'by norm_num', 'Log2p1': 'by push_cast; linarith only [Mathri.Real.log2_gt, Mathri.Real.log2_lt]',
             'Log10p1': 'by push_cast; linarith only [Mathri.Exp10m1.ln10_gt, Mathri.Exp10m1.ln10_lt]'}[fam]
    c0l = {'Log1p': 'by norm_num',
           'Log2p1': 'by rw [abs_of_nonneg (by norm_num)]; push_cast; linarith only [Mathri.Real.log2_lt]',
           'Log10p1': 'by rw [abs_of_nonneg (by norm_num)]; push_cast; linarith only [Mathri.Exp10m1.ln10_lt]'}[fam]
    low = {'Log1p': '', 'Log2p1': 'import Mathri.Real.Log2\n',
           'Log10p1': 'import Mathri.Exp10m1.Real\n'}[fam]
    hb = 'fun _ => rfl' if e else 'by decide'
    m, g, chh, c2 = two(L)
    B = 'true' if e else 'false'
    body = f'''/-
Generated by `tools/gen/log/synth_log1p64_mid.py`; do not edit.

The data of the binary64 `{fam.lower()}` on the kernel of the fast path of `{p['log'].lower()}_cr` ({p['base']}): the words
`D` of `cr`, `p0` and `in` (`Mathri.Log1p.F64.DDFn`), and `Q4`, `Q3` of `p4` and `p12`
(`Mathri.Log1p.F64.DDMid`), with the checks of each (`inst`, `instQ4`, `instQ3`). `DN` and `W`: without FMA
(`Mathri.Log1p.F64.NoFma.Spec`, `Mathri.Log1p.F64.NoFma.Mid`; checks `…N`).
-/
import Mathri.Log1p.F64.DDMid
import Mathri.Log1p.F64.NoFma.Spec
import Mathri.{p['log']}.F64.CR.FastData
{low}import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.{fam}.F64.DDData

open Mathri.Log Mathri.Log1p Mathri.Log2 Mathri.F64 Mathri.{p['log']}.F64.CR

/-- The words of `cr`, `p0` and `in`. -/
def D : LFWords := {{ FastData.P with cE := 0x{word(float(p['cE'] / 2 ** 53)):016x} }}

/-- **The instance of `cr`, `p0` and `in`.** -/
theorem inst : LpInst {B} D {p['lean']} {p['lo']}#64 where
  base := {hb}
  lo_le := by decide
  lo_lt := by decide
  inst := ⟨_, _, _, _, _, _, {p['kappa']}, BBB, _, {p['cE']}, _, _, _, _, _, _,
    ⟨FastData.tab.hL, FastData.tab.dec, FastData.tab.base, FastData.tab.tab⟩,
    ⟨by decide +kernel, by decide +kernel, FastData.poly.poly⟩, by norm_num, {upper}, {upper}, {c0l}⟩

/-- `1/L` in two words. -/
def W : LNWords := {{ chh := 0x{word(float(chh)):016x}, c2 := 0x{word(float(c2)):016x} }}

/-- The words of `cr`, `p0` and `in` without FMA. -/
def DN : LFWords := {{ FastData.P with cE := 0x{word(float(p['cN'] / 2 ** 53)):016x} }}

/-- **The instance without FMA.** -/
theorem instN : LnInst {B} DN W {p['lean']} {p['lo']}#64 where
  base := {hb}
  lo_le := by decide
  lo_lt := by decide
  inst := ⟨_, _, _, _, _, _, {p['kappa']}, BBB, _, {p['cN']}, _, _, _, _, _, _,
    ⟨FastData.tab.hL, FastData.tab.dec, FastData.tab.base, FastData.tab.tab⟩,
    ⟨by decide +kernel, by decide +kernel, FastData.poly.poly⟩, by norm_num, {upper}, {upper}, {c0l},
    by decide +kernel, {m}, {g}, {rat(chh)}, {rat(c2)}, by decide +kernel⟩
'''
    b0 = {'Log1p': '500001 / 1000000', 'Log2p1': '180337 / 250000', 'Log10p1': '54287 / 250000'}[fam]
    body = body.replace('BBB', b0)
    for name, deg in (('Q4', 4), ('Q3', 3)):
        cs, phi = fit(deg, L)
        t = poly(name, deg == 4, cs, phi, lower, p['lean'], e)
        body += t.replace('BASE_E', B).replace('BASE_H', hb).replace('BASE_C', c0l).replace('BASE_P', upper)
    body += f'\nend Mathri.{fam}.F64.DDData\n'
    path = os.path.join(ROOT, 'Mathri', fam, 'F64', 'DDData.lean')
    with open(path, 'w') as f:
        f.write(as_module(body, private_imports=r'FloatLib\.Tactic.*'))
    print(path)


if __name__ == '__main__':
    for fam in BASES:
        main(fam)
