#!/usr/bin/env python3
"""The polynomials of the binary64 ellint_3 (docs/ellint_3.md): writes Mathri/Special/Ellint3/F64/Poly.lean.

With R(e) = int_0^1 du/(1 + e u^2):
  qp   (R(e) - 1 + e/3)/e^2, |e| <= 0.1725        ps   (R(e) - 1)/e, |e| <= 0.01
  pa   (R(e) - 1)/e, |e| <= 0.001 (the arctangent after its table)
all by the series of R, its coefficients rounded.
usage: python3 -X utf8 tools/gen/ellint/gen_ellint3_64.py [--bounds FILE]   (--bounds: a file that prints the error bounds)
"""
import os
import sys

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import gen_ell64_poly as G  # noqa: E402
from fractions import Fraction as Q  # noqa: E402
from leanmod import as_module  # noqa: E402

S = 256
TAY = {'qp': [Q((-1) ** i, 2 * i + 5) for i in range(21)], 'ps': [Q((-1) ** (i + 1), 2 * i + 3) for i in range(8)],
       'pa': [Q((-1) ** (i + 1), 2 * i + 3) for i in range(6)]}
CS = {n: [G.dbl(t) for t in v] for n, v in TAY.items()}
WHAT = {'qp': '`(R(e) - 1 + e/3)/e²`, `|e| ≤ 0.1725`', 'ps': '`(R(e) - 1)/e`, `|e| ≤ 0.01`', 'pa': '`(R(e) - 1)/e`, `|e| ≤ 0.001`'}
R = {'qp': Q(1725, 10000), 'ps': Q(1, 100), 'pa': Q(1, 1000)}
EZ = {'qp': 53, 'ps': 57, 'pa': 61}
B = {'qp': 1, 'ps': 1, 'pa': Q(49, 64)}  # the errors of the polynomials in 2^-53
CAP = {'qp': Q(1, 4), 'ps': Q(7, 20), 'pa': Q(67, 200)}
NT = {'qp': 23, 'ps': 9, 'pa': 7}    # terms of R
SER = {'qp': 58, 'ps': 57, 'pa': 57}  # the series, 2^-SER
FAC = {'qp': ('e ^ 2', 'rcI e - 1 + e / 3', 2), 'ps': ('e', 'rcI e - 1', 1), 'pa': ('e', 'rcI e - 1', 1)}
EX = {'qp': Q(1, 2), 'ps': Q(1, 2), 'pa': Q(5, 16)}  # the coefficients and the series, 2^-53

rat = G.rat
G.WHAT.update(WHAT)
G.POLY.clear()
G.POLY.update({n: (CS[n], G.one) for n in CS})
G.IN.clear()
G.IN.update({n: [(R[n].numerator * 2 ** S // R[n].denominator + 1, 2 ** (S - EZ[n]))] for n in CS})
G.B.clear()
G.B.update(B)


def ideal(cs, z):
    """The value as Estrin's scheme has it."""
    v, w = [f'wv 0x{G.word(c):016x}' for c in cs], f'({z})'
    while len(v) > 1:
        v = [f'({w} * {v[i + 1]} + {v[i]})' for i in range(0, len(v) - 1, 2)] + (v[-1:] if len(v) & 1 else [])
        w = f'({w} * {w})'
    return v[0]


def lst(v):
    return '[' + ', '.join(rat(c) for c in v) + ']'


def thm(n):
    cs, tay, (fac, val, pw) = CS[n], TAY[n], FAC[n]
    av, b2 = G.av(n), int(G.B[n] * 2 ** (S - 53))
    idl = f'''refine Eq.trans (b := {ideal(cs, 'e')}) rfl ?_
      rw [{G.rws(cs)}]
      simp only [pv_cons, pv_nil]; push_cast; ring'''
    return f'''
private theorem {n}_series {{e : ℝ}} (he : |e| ≤ {rat(R[n])}) : |{fac} * pv {lst(tay)} e - ({val})| ≤ 1 / 2 ^ {SER[n]} * |{fac}| := by
  have t := rcI_taylor (lt_of_le_of_lt he (by norm_num)) {NT[n]}
  have r : |e| ^ {NT[n]} / (1 - |e|) / (2 * ({NT[n]} : ℕ) + 1) ≤ 1 / 2 ^ {SER[n]} * |{fac}| := by
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by linarith only [he])]
    have k : |e| ^ {NT[n] - pw} ≤ ({rat(R[n])}) ^ {NT[n] - pw} := pow_le_pow_left₀ (abs_nonneg e) he {NT[n] - pw}
    have p : 0 ≤ |{fac}| := abs_nonneg _
    have k1 := mul_le_mul_of_nonneg_left k p
    have k2 := mul_le_mul_of_nonneg_left he p
    have w : |e| ^ {NT[n]} = |{fac}| * |e| ^ {NT[n] - pw} := by {'rw [abs_pow, ← pow_add]' if pw > 1 else 'rw [← pow_succ\']'}
    rw [w]
    refine k1.trans ?_
    generalize |{fac}| = W at k2 p ⊢
    push_cast
    rw [show (2 : ℝ) * {NT[n]} + 1 = {2 * NT[n] + 1} by norm_num]
    linarith only [k2, p]
  have w : {fac} * pv {lst(tay)} e - ({val}) = -(rcI e - rcT {NT[n]} e) := by
    unfold rcT
    simp only [pv_cons, pv_nil, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  rw [w, abs_neg]
  exact t.trans r

private theorem {n}_poly {{e : ℝ}} (he : |e| ≤ {rat(R[n])}) : |pv {lst(cs)} e - pv {lst(tay)} e| ≤ 1 / 2 ^ 55 := by
  have h := abs_pv_le (r := {rat(R[n])}) (s := e) (by push_cast; exact he) {lst([c - t for c, t in zip(cs, tay)])}
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 ^ 55 : ℚ) by decide +kernel))
  refine (le_of_eq ?_).trans (h2.trans (by norm_num))
  simp only [pv_cons, pv_nil]
  push_cast; congr 1; ring

/-- **The polynomial** at a double near `e`. -/
theorem {n}_near (b : Bool) {{z : Binary64}} (fz : Fin64 z) {{e : ℝ}} (he : |e| ≤ {rat(R[n])}) (hz : |val z - e| ≤ 1 / 2 ^ {EZ[n]}) :
    Fin64 ({n}F b z) ∧ |val ({n}F b z)| ≤ {rat(CAP[n])} ∧ |{fac} * val ({n}F b z) - ({val})| ≤ ({rat(B[n])} + {rat(EX[n])}) / 2 ^ 53 * |{fac}| := by
  have g : SL.Goods 1 {av} [z] [e] :=
    ⟨avB_good fz (he.trans (by norm_num)) (hz.trans (by norm_num)), trivial⟩
  have id : (SL.irun {n}Ops [z] [e]).getD 0 0 = pv {lst(cs)} e ∧
      (SL.irun {n}OpsN [z] [e]).getD 0 0 = pv {lst(cs)} e := by
    constructor
    · {idl}
    · {idl}
  obtain ⟨f, e1⟩ : Fin64 ({n}F b z) ∧ |val ({n}F b z) - pv {lst(cs)} e| ≤ {b2} / 2 ^ 256 := by
    cases b
    · have := poly_run {n}_ok.2 g; rw [id.2] at this; exact_mod_cast this
    · have := poly_run {n}_ok.1 g; rw [id.1] at this; exact_mod_cast this
  have e2 := {n}_poly he
  have e3 := {n}_series he
  have d := (abs_sub_le _ (pv {lst(cs)} e) (pv {lst(tay)} e)).trans (add_le_add e1 e2)
  have tb : |pv {lst(tay)} e| ≤ {rat(CAP[n] - Q(1, 1000))} := by
    have h := abs_pv_le (r := {rat(R[n])}) (s := e) (by push_cast; exact he) {lst(tay)}
    exact (h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ ({rat(CAP[n] - Q(1, 1000))} : ℚ) by decide +kernel))).trans (by norm_num)
  refine ⟨f, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val ({n}F b z)) (pv {lst(tay)} e)
    linarith only [this, d, tb]
  · have p : 0 ≤ |{fac}| := abs_nonneg _
    have k := mul_le_mul_of_nonneg_left d p
    have a := abs_add_le ({fac} * (val ({n}F b z) - pv {lst(tay)} e)) ({fac} * pv {lst(tay)} e - ({val}))
    rw [show {fac} * (val ({n}F b z) - pv {lst(tay)} e) + ({fac} * pv {lst(tay)} e - ({val})) = {fac} * val ({n}F b z) - ({val}) by ring, abs_mul] at a
    linarith only [k, a, e3, p]
'''


HEAD = '''/-
Generated by tools/gen/ellint/gen_ellint3_64.py: the polynomials of the binary64 `ellint_3`, for `R(e) = ∫₀¹ du/(1 + e u²)`
(`Mathri.Real.rcI`), with their errors.
-/
import Mathri.Special.F64.SlPoly
import Mathri.IR.SL
%s
namespace Mathri.Special.Ellint3.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

'''


def main():
    if '--bounds' in sys.argv:
        body = HEAD % '' + G.ops()
        for n in CS:
            for x in ('', 'N'):
                body += f'#eval (SL.absRun polyCfg {n}Ops{x} {G.av(n)}).map fun l => l.head?.map fun t => (t.p, t.e / 2 ^ (256 - 60), t.m / 2 ^ (256 - 10))\n'
        open(sys.argv[-1], 'w', encoding='utf-8', newline='\n').write(body)
        return
    body = HEAD % '''import Mathri.IR.SL.Exact
import Mathri.Special.Real.RcSer
import Mathri.Real.ListPoly
import Mathri.F64.Exact
import Mathlib.Tactic
''' + G.ops() + G.fns() + '''
open Mathri.Real _root_.Real

/-- The value of a word. -/
private noncomputable def wv (w : ℕ) : ℝ := val (SL.word w)

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : wv w = q := (of_decodes h).2
''' + ''.join(thm(n) for n in CS) + '\nend Mathri.Special.Ellint3.F64\n'
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..', 'Mathri', 'Special', 'Ellint3', 'F64', 'Poly.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, 'w', encoding='utf-8', newline='\n').write(as_module(body, private_imports=r'Mathri\.(IR\.SL\.Exact|Real\.ListPoly|F64\.Exact)|Mathlib\.Tactic'))


if __name__ == '__main__':
    main()
