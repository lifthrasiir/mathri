#!/usr/bin/env python3
"""The polynomials of the binary64 incomplete elliptic integrals (docs/ellint_1.md): writes Mathri/Special/F64/EllPoly.lean
and its parts EllPolyAt, EllPolyAl, EllPolyP (p0, wt) and EllPolyXf; EllPoly itself has xe.

  at    (2 atan h - 2h)/h^3 in z = h^2, |h| <= 0.127       al    the same for |h| <= 0.2
  p0    (P(mu) - 1)/mu                                     xf, xe  X and Y of Mathri/Special/Real/EllGaussEnd.lean in mu, S^2
  wt    1 - mu/2 - W(mu) over mu^2
usage: .venv-win/Scripts/python.exe -X utf8 tools/gen/ellint/gen_ell64_poly.py [--bounds]   (--bounds: a file that prints the error bounds)
"""
import os
import struct
import sys
from fractions import Fraction as Q

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

mp.mp.prec = 300
S = 256


def word(q):
    return struct.unpack('<Q', struct.pack('<d', float(q)))[0]


def dbl(q):
    return Q(float(q))


def fit(T, n):
    """Interpolation of (2 atan sqrt z - 2 sqrt z)/(z sqrt z) at the Chebyshev nodes of [0, T], degree n."""
    T = mp.mpf(T)

    def f(z):
        r = mp.sqrt(z)
        return (2 * mp.atan(r) - 2 * r) / (z * r)
    xs = [T / 2 * (1 + mp.cos(mp.pi * (2 * i + 1) / (2 * n + 2))) for i in range(n + 1)]
    A = mp.matrix(n + 1, n + 1)
    b = mp.matrix(n + 1, 1)
    for i, x in enumerate(xs):
        b[i] = f(x)
        for j in range(n + 1):
            A[i, j] = x ** j
    return [dbl(float(v)) for v in mp.lu_solve(A, b)]


a = [Q(1)]
for j in range(1, 7):
    a.append(a[-1] * Q(2 * j - 1, 2 * j))
e = [Q(1)]
for j in range(1, 7):
    e.append(e[-1] * Q(2 * j - 3, 2 * j))
p = [[Q(0)]]
for j in range(1, 7):
    q = [Q(2 * j - 1, 2 * j) * x for x in p[-1]] + [Q(0)] * (j - len(p[-1]))
    q[j - 1] += Q(1, 2 * j)
    p.append(q)
XF = [[a[j] * x for x in p[j]] for j in range(1, 6)]
XE = [[e[j] * x for x in p[j]] for j in range(1, 6)]
P0 = [a[j] ** 2 for j in range(1, 6)]
WT = [Q(1, 16), Q(1, 32), Q(41, 2048), Q(59, 4096)]


class Ops:
    """Lines of an SL program, a product and a sum where there is no FMA."""

    def __init__(self, fma):
        self.fma, self.L, self.n = fma, [], 0

    def let(self, name, t):
        self.L.append(f'  {name} := {t};')
        return name

    def mad(self, name, x, y, z):
        if self.fma:
            return self.let(name, f'fma({x}, {y}, {z})')
        self.n += 1
        m = self.let(f'm{self.n}', f'{x} * {y}')
        return self.let(name, f'{m} + {z}')

    def estrin(self, pre, cs, pw):
        """cs: the terms from the constant on; pw: the names of the powers 1, 2, 4, 8."""
        v, k, n = list(cs), 0, 0
        while len(v) > 1:
            w = []
            for i in range(0, len(v) - 1, 2):
                n += 1
                w.append(self.mad(f'{pre}{n}', pw[k], v[i + 1], v[i]))
            if len(v) & 1:
                w.append(v[-1])
            v, k = w, k + 1
        return v[0]


def hexw(q):
    return '0x%016x' % word(q)


def powers(o, x, n, pre):
    r = [x]
    k = 1
    while 2 * k < n:
        r.append(o.let(f'{pre}{2 * k}', f'{r[-1]} * {r[-1]}'))
        k *= 2
    return r


def one(cs, fma):
    o = Ops(fma)
    o.estrin('e', [hexw(c) for c in cs], powers(o, 'z', len(cs), 'z'))
    return 'sl% [z] {\n' + '\n'.join(o.L) + ' }'


def two(X, fma):
    o = Ops(fma)
    pz, py = powers(o, 'z', 5, 'z'), powers(o, 'y', 5, 'y')
    rows = [o.estrin(f'r{j}_', [hexw(c) for c in X[j]], pz) for j in range(5)]
    o.estrin('q', rows, py)
    return 'sl% [z, y] {\n' + '\n'.join(o.L) + ' }'


AT, AL = fit('0.016129', 6), fit('0.04', 8)
POLY = {'at': (AT, one), 'al': (AL, one), 'p0': (P0, one), 'xf': (XF, two), 'xe': (XE, two), 'wt': (WT, one)}
# the inputs' ideals and errors: mu <= 1/8 within 2^-53, S^2 <= 9/8 within 2^-48, z within 2^-58
MU, SQ = (2 ** (S - 3), 2 ** (S - 53)), (9 * 2 ** (S - 3), 2 ** (S - 48))
# the lists of the operands begin with the last variable
IN = {'at': [(2 ** S // 62 + 1, 2 ** (S - 58))], 'al': [(2 ** S // 25 + 1, 2 ** (S - 56))], 'p0': [MU], 'xf': [MU, SQ], 'xe': [MU, SQ], 'wt': [MU]}
WHAT = {'at': '`(2·arctan h - 2h)/h³` in `z = h²`, `|h| ≤ 0.127`', 'al': '`(2·arctan h - 2h)/h³` in `z = h²`, `|h| ≤ 0.2`', 'p0': '`(P(μ) - 1)/μ`',
        'xf': '`X(μ, S²)` of `Mathri.Real.ellX`', 'xe': '`Y(μ, S²)` of `Mathri.Real.ellY`', 'wt': '`(1 - μ/2 - W(μ))/μ²`'}
B = {'at': 2, 'al': 3, 'p0': 1, 'xf': 2, 'xe': 2, 'wt': 1}  # the errors in 2^-53


def rat(q):
    return f'{q.numerator}' if q.denominator == 1 else f'{q.numerator} / {q.denominator}'


def av(n):
    return '[' + ', '.join(f'avB {m} {x}' for m, x in IN[n]) + ']'


def ops(ns=POLY):
    o = []
    for n, (cs, f) in ((n, POLY[n]) for n in ns):
        o.append(f'/-- {WHAT[n]}. -/\ndef {n}Ops : List SL.Op := {f(cs, True)}\n\n/-- The same without FMA. -/\ndef {n}OpsN : List SL.Op := {f(cs, False)}\n')
    return '\n'.join(o)


HEAD = '''/-
Generated by tools/gen/ellint/gen_ell64_poly.py: the polynomials of the end of Gauss's transformation in binary64, with their
errors.
-/
import Mathri.Special.F64.SlPoly
import Mathri.IR.SL
%s
namespace Mathri.Special.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

'''


def words(cs):
    r = {}
    for c in cs:
        r.setdefault(word(c), dbl(c))
    return r


def rws(cs):
    return ',\n    '.join(f'wv_of (w := 0x{w:016x}) (q := {rat(q)}) (by decide +kernel)' for w, q in words(cs).items())


def atan_thm(n, cs, T, N, hmax, zt, ez, tail):
    D = [cs[i] if i < len(cs) else Q(0) for i in range(N - 1)]
    tay = [Q((-1) ** j * 2, 2 * j + 1) for j in range(1, N)]
    dl = ', '.join(rat(D[i] - tay[i]) for i in range(N - 1))
    return f'''
/-- The terms of the series after the first, `/h³`. -/
private noncomputable def {n}T (z : ℝ) : ℝ := pv [{', '.join(rat(t) for t in tay)}] z

private theorem {n}_series {{h : ℝ}} (hh : |h| ≤ {hmax}) : |2 * arctan h - 2 * h - h * h ^ 2 * {n}T (h ^ 2)| ≤ 1 / 2 ^ 59 * (|h| * h ^ 2) := by
  have e := Mathri.Real.atan_series_err (lt_of_le_of_lt hh (by norm_num)) {N}
  have z0 : 0 ≤ h ^ 2 := sq_nonneg h
  have z1 : h ^ 2 ≤ {zt} := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg h) hh 2).trans (by norm_num)
  have r : |h| * (h ^ 2) ^ {N} / (1 - h ^ 2) ≤ 1 / 2 ^ 60 * (|h| * h ^ 2) := by
    rw [div_le_iff₀ (by linarith only [z1])]
    have k : (h ^ 2) ^ {N - 1} ≤ 1 / 2 ^ 61 := (pow_le_pow_left₀ z0 z1 {N - 1}).trans (by norm_num)
    have p : 0 ≤ |h| * h ^ 2 := by positivity
    have k1 := mul_le_mul_of_nonneg_left k p
    have k2 := mul_le_mul_of_nonneg_left z1 p
    rw [pow_succ]; linarith only [k1, k2, p]
  have w : 2 * arctan h - 2 * h - h * h ^ 2 * {n}T (h ^ 2) = 2 * (arctan h - ∑ i ∈ Finset.range {N}, (-1 : ℝ) ^ i * h ^ (2 * i + 1) / (2 * i + 1)) := by
    unfold {n}T
    simp only [pv_cons, pv_nil, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  rw [w, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [e, r]

private theorem {n}_poly {{z : ℝ}} (z0 : 0 ≤ z) (z1 : z ≤ {zt}) : |pv [{', '.join(rat(c) for c in cs)}] z - {n}T z| ≤ 1 / 2 ^ 54 := by
  have h := abs_pv_le_pbnd [{dl}] (w := {zt} / 64) (by norm_num) 64 0 (s := z) (by push_cast; linarith only [z0]) (by push_cast; linarith only [z1])
  have h2 := h.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (1 / 2 ^ 54 : ℚ) by decide +kernel))
  refine (le_of_eq ?_).trans (h2.trans (by norm_num))
  unfold {n}T
  simp only [pv_cons, pv_nil]
  push_cast; congr 1; ring

/-- **`2·arctan h`** by the polynomial at a double near `h²`. -/
theorem {n}_near (b : Bool) {{z : Binary64}} (fz : Fin64 z) {{h : ℝ}} (hh : |h| ≤ {hmax}) (hz : |val z - h ^ 2| ≤ 1 / 2 ^ {ez}) :
    Fin64 ({n}F b z) ∧ |val ({n}F b z)| ≤ 7 / 10 ∧ |h * h ^ 2 * val ({n}F b z) - (2 * arctan h - 2 * h)| ≤ {B[n] + 1} / 2 ^ 53 * (|h| * h ^ 2) := by
  have z0 : 0 ≤ h ^ 2 := sq_nonneg h
  have z1 : h ^ 2 ≤ {zt} := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg h) hh 2).trans (by norm_num)
  have g : SL.Goods 1 {av(n)} [z] [h ^ 2] :=
    ⟨avB_good fz (by rw [abs_of_nonneg z0]; exact z1.trans (by norm_num)) (hz.trans (by norm_num)), trivial⟩
  have id : (SL.irun {n}Ops [z] [h ^ 2]).getD 0 0 = pv [{', '.join(rat(c) for c in cs)}] (h ^ 2) ∧
      (SL.irun {n}OpsN [z] [h ^ 2]).getD 0 0 = pv [{', '.join(rat(c) for c in cs)}] (h ^ 2) := by
    constructor
    · refine Eq.trans (b := {ideal(cs, 'h ^ 2')}) rfl ?_
      rw [{rws(cs)}]
      simp only [pv_cons, pv_nil]; push_cast; ring
    · refine Eq.trans (b := {ideal(cs, 'h ^ 2')}) rfl ?_
      rw [{rws(cs)}]
      simp only [pv_cons, pv_nil]; push_cast; ring
  obtain ⟨f, e⟩ : Fin64 ({n}F b z) ∧ |val ({n}F b z) - pv [{', '.join(rat(c) for c in cs)}] (h ^ 2)| ≤ {B[n] * 2 ** (S - 53)} / 2 ^ 256 := by
    cases b
    · have := poly_run {n}_ok.2 g; rw [id.2] at this; exact_mod_cast this
    · have := poly_run {n}_ok.1 g; rw [id.1] at this; exact_mod_cast this
  have e2 := {n}_poly z0 z1
  have e3 := {n}_series hh
  have d : |val ({n}F b z) - {n}T (h ^ 2)| ≤ {B[n]} / 2 ^ 53 + 1 / 2 ^ 54 := by
    refine (abs_sub_le _ (pv [{', '.join(rat(c) for c in cs)}] (h ^ 2)) _).trans (add_le_add (e.trans (by norm_num)) e2)
  have tb : |{n}T (h ^ 2)| ≤ 69 / 100 := by
    have k := Mathri.Real.abs_pv_le_pbnd [{', '.join(rat(t) for t in tay)}] (w := {zt} / 16) (by norm_num) 16 0 (s := h ^ 2) (by push_cast; linarith only [z0]) (by push_cast; linarith only [z1])
    have := k.trans ((Rat.cast_le (K := ℝ)).2 (show _ ≤ (68 / 100 : ℚ) by decide +kernel))
    exact this.trans (by norm_num)
  refine ⟨f, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val ({n}F b z)) ({n}T (h ^ 2))
    norm_num at d tb ⊢; linarith only [this, d, tb]
  · have p : 0 ≤ |h| * h ^ 2 := by positivity
    have k := mul_le_mul_of_nonneg_left d p
    have a : |h * h ^ 2 * (val ({n}F b z) - {n}T (h ^ 2))| ≤ |h| * h ^ 2 * ({B[n]} / 2 ^ 53 + 1 / 2 ^ 54) := by
      rw [abs_mul, abs_mul, abs_of_nonneg z0]; exact k
    have := abs_sub (h * h ^ 2 * (val ({n}F b z) - {n}T (h ^ 2))) (2 * arctan h - 2 * h - h * h ^ 2 * {n}T (h ^ 2))
    rw [show h * h ^ 2 * (val ({n}F b z) - {n}T (h ^ 2)) - (2 * arctan h - 2 * h - h * h ^ 2 * {n}T (h ^ 2)) = h * h ^ 2 * val ({n}F b z) - (2 * arctan h - 2 * h) by ring] at this
    linarith only [this, a, e3, p]
'''


def dyad_thm(n, cs, T):
    """A polynomial in mu with coefficients that are doubles."""
    return f'''
/-- {WHAT[n]}. -/
noncomputable def {n}T (μ : ℝ) : ℝ := {' + '.join(f'{rat(c)} * μ ^ {i}' for i, c in enumerate(cs))}

theorem {n}_near (b : Bool) {{m : Binary64}} (fm : Fin64 m) {{μ : ℝ}} (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (hm : |val m - μ| ≤ 1 / 2 ^ 53) :
    Fin64 ({n}F b m) ∧ |val ({n}F b m) - {n}T μ| ≤ {B[n]} / 2 ^ 53 := by
  have g : SL.Goods 1 {av(n)} [m] [μ] :=
    ⟨avB_good fm (by rw [abs_of_nonneg m0]; exact m1.trans (by norm_num)) (hm.trans (by norm_num)), trivial⟩
  have id : (SL.irun {n}Ops [m] [μ]).getD 0 0 = {n}T μ ∧ (SL.irun {n}OpsN [m] [μ]).getD 0 0 = {n}T μ := by
    constructor
    · refine Eq.trans (b := {ideal(cs, 'μ')}) rfl ?_
      rw [{rws(cs)}]
      unfold {n}T; push_cast; ring
    · refine Eq.trans (b := {ideal(cs, 'μ')}) rfl ?_
      rw [{rws(cs)}]
      unfold {n}T; push_cast; ring
  cases b
  · have := poly_run {n}_ok.2 g; rw [id.2] at this; exact ⟨this.1, this.2.trans (by norm_num)⟩
  · have := poly_run {n}_ok.1 g; rw [id.1] at this; exact ⟨this.1, this.2.trans (by norm_num)⟩
'''


def two_thm(n, X, ell):
    cs = [c for r in X for c in r]
    row = [ideal(r, 'S2') for r in X]
    y = '(μ)'
    y2, w = f'({y} * {y})', row
    q = f'(({y2} * {y2}) * {w[4]} + ({y2} * ({y} * {w[3]} + {w[2]}) + ({y} * {w[1]} + {w[0]})))'
    dl = [(i, j, dbl(c) - c) for i, r in enumerate(X) for j, c in enumerate(r) if dbl(c) != c]
    err = ' + '.join(f'{rat(d) if d > 0 else "(" + rat(d) + ")"} * (μ ^ {i} * S2 ^ {j})' for i, j, d in dl)
    idl = f'''refine Eq.trans (b := {q}) rfl ?_
      rw [{rws(cs)}]
      unfold {ell}; push_cast; ring'''
    return f'''
theorem {n}_near (b : Bool) {{m q : Binary64}} (fm : Fin64 m) (fq : Fin64 q) {{μ S2 : ℝ}} (m0 : 0 ≤ μ) (m1 : μ ≤ 1 / 8) (hm : |val m - μ| ≤ 1 / 2 ^ 53)
    (q0 : 0 ≤ S2) (q1 : S2 ≤ 9 / 8) (hq : |val q - S2| ≤ 1 / 2 ^ 48) :
    Fin64 ({n}F b m q) ∧ |val ({n}F b m q) - {ell} μ S2| ≤ {B[n] + 1} / 2 ^ 53 := by
  have g : SL.Goods 1 {av(n)} [m, q] [μ, S2] :=
    ⟨avB_good fm (by rw [abs_of_nonneg m0]; exact m1.trans (by norm_num)) (hm.trans (by norm_num)),
      avB_good fq (by rw [abs_of_nonneg q0]; exact q1.trans (by norm_num)) (hq.trans (by norm_num)), trivial⟩
  have id : (SL.irun {n}Ops [m, q] [μ, S2]).getD 0 0 = {ell} μ S2 + ({err}) ∧
      (SL.irun {n}OpsN [m, q] [μ, S2]).getD 0 0 = {ell} μ S2 + ({err}) := by
    constructor
    · {idl}
    · {idl}
  have pw : ∀ i j : ℕ, j ≤ 4 → 0 ≤ μ ^ i * S2 ^ j ∧ μ ^ i * S2 ^ j ≤ 2 := by
    intro i j hj
    have a := pow_le_one₀ (n := i) m0 (m1.trans (by norm_num))
    have b : S2 ^ j ≤ 2 := (pow_le_pow_left₀ q0 q1 j).trans ((pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num))
    exact ⟨by positivity, (mul_le_mul a b (by positivity) (by norm_num)).trans (by norm_num)⟩
  have d : |{err}| ≤ 1 / 2 ^ 54 := by
    {chr(10).join('    have h%d := pw %d %d (by norm_num)' % (k, i, j) for k, (i, j, _) in enumerate(dl)).strip()}
    rw [abs_le]; constructor <;> linarith only [{', '.join('h%d.1, h%d.2' % (k, k) for k in range(len(dl)))}]
  have fin : ∀ v : ℝ, |v - ({ell} μ S2 + ({err}))| ≤ {B[n] * 2 ** (S - 53)} / 2 ^ 256 → |v - {ell} μ S2| ≤ {B[n] + 1} / 2 ^ 53 := by
    intro v hv
    have := abs_add_le (v - ({ell} μ S2 + ({err}))) ({err})
    rw [show v - ({ell} μ S2 + ({err})) + ({err}) = v - {ell} μ S2 by ring] at this
    norm_num at this hv d ⊢; linarith only [this, hv, d]
  cases b
  · have := poly_run {n}_ok.2 g; rw [id.2] at this; exact ⟨this.1, fin _ (by exact_mod_cast this.2)⟩
  · have := poly_run {n}_ok.1 g; rw [id.1] at this; exact ⟨this.1, fin _ (by exact_mod_cast this.2)⟩
'''


def fns(ns):
    o = ''
    for n, (cs, f) in ((n, POLY[n]) for n in ns):
        two_ = f is two
        a, l = ('(m q : Binary64)', '[m, q]') if two_ else ('(z : Binary64)', '[z]')
        g, r = ('.f64 :: .f64 :: Γ', '(.cons m (.cons q ρ))') if two_ else ('.f64 :: Γ', '(.cons z ρ)')
        k, v = (2, 'm q') if two_ else (1, 'z')
        o += f'''
/-- {WHAT[n]}. -/
def {n}F (b : Bool) {a} : Binary64 := polyF (if b then {n}Ops else {n}OpsN) {l}

/-- `{n}F`, on `{l[:-1]}, …]`. -/
def {n}IR (b : Bool) {{Γ : List Ty}} : Exp ({g}) .f64 :=
  if b then SL.compile (Γ := Γ) {n}Ops {k} (SL.varIR (SL.after {n}Ops {k}) 0)
  else SL.compile (Γ := Γ) {n}OpsN {k} (SL.varIR (SL.after {n}OpsN {k}) 0)

theorem {n}IR_eval (b : Bool) {{Γ : List Ty}} (pool : ℕ → Binary32) {a} (ρ : Env Γ) :
    ({n}IR b).evalP pool {r} = {n}F b {v} := by
  cases b
  · exact (SL.compile_eval pool {n}OpsN {k} _ (Γ := Γ) {r}).trans (SL.varIR_run pool {n}OpsN {k} 0 _)
  · exact (SL.compile_eval pool {n}Ops {k} _ (Γ := Γ) {r}).trans (SL.varIR_run pool {n}Ops {k} 0 _)

private theorem {n}_ok : polyOK {n}Ops {av(n)} {B[n] * 2 ** (S - 53)} = true ∧ polyOK {n}OpsN {av(n)} {B[n] * 2 ** (S - 53)} = true := by
  decide +kernel
'''
    return o


def ideal(cs, z):
    """The value as Estrin's scheme has it."""
    pw = {1: f'({z})'}
    pw[2] = f'({pw[1]} * {pw[1]})'
    pw[4] = f'({pw[2]} * {pw[2]})'
    pw[8] = f'({pw[4]} * {pw[4]})'
    v, k = [f'wv 0x{word(c):016x}' if isinstance(c, Q) else c for c in cs], 1
    while len(v) > 1:
        w = [f'({pw[k]} * {v[i + 1]} + {v[i]})' for i in range(0, len(v) - 1, 2)]
        if len(v) & 1:
            w.append(v[-1])
        v, k = w, 2 * k
    return v[0]


def main():
    body = HEAD % '' + ops()
    if '--bounds' in sys.argv:
        for n in POLY:
            for x in ('', 'N'):
                body += f'#eval (SL.absRun polyCfg {n}Ops{x} {av(n)}).map fun l => l.head?.map fun t => (t.p, t.e / 2 ^ (256 - 60), t.m / 2 ^ (256 - 10))\n'
        open(sys.argv[-1], 'w', encoding='utf-8', newline='\n').write(body)
        return
    thm = {'at': lambda: atan_thm('at', AT, .016129, 12, '127 / 1000', '16129 / 1000000', 58, None),
           'al': lambda: atan_thm('al', AL, .04, 15, '1 / 5', '1 / 25', 56, None),
           'p0': lambda: dyad_thm('p0', P0, None), 'wt': lambda: dyad_thm('wt', WT, None),
           'xf': lambda: two_thm('xf', XF, 'ellX'), 'xe': lambda: two_thm('xe', XE, 'ellY')}
    parts = {'EllPolyAt': ['at'], 'EllPolyAl': ['al'], 'EllPolyP': ['p0', 'wt'], 'EllPolyXf': ['xf'], 'EllPoly': ['xe']}
    for mod, ns in parts.items():
        more = ''.join(f'import Mathri.Special.F64.{m}\n' for m in parts if m != 'EllPoly') if mod == 'EllPoly' else ''
        body = HEAD % (more + '''import Mathri.IR.SL.Exact
import Mathri.Special.Real.EllGaussEnd
import Mathri.Real.Atan
import Mathri.Real.PieceBound
import Mathri.F64.Exact
import Mathlib.Tactic
''') + ops(ns) + fns(ns) + '''
open Mathri.Real _root_.Real

/-- The value of a word. -/
private noncomputable def wv (w : ℕ) : ℝ := val (SL.word w)

private theorem wv_of {w : ℕ} {q : ℚ} (h : decodes w q = true) : wv w = q := (of_decodes h).2
''' + ''.join(thm[n]() for n in ns) + '\nend Mathri.Special.F64\n'
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..', 'Mathri', 'Special', 'F64', mod + '.lean')
        open(path, 'w', encoding='utf-8', newline='\n').write(as_module(body, private_imports=r'Mathri\.(IR\.SL\.Exact|Real\.Atan|Real\.PieceBound|F64\.Exact)|Mathlib\.Tactic'))


if __name__ == '__main__':
    main()
