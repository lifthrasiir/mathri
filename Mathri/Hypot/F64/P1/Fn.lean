/-
`hypot` within 2 ulp: `√(x·x + y·y)`, three operations in any order of the arguments and without FMA, on
`|x|, |y| < 2^499` and `2^-900 ≤ x² + y² < 2^1000` (`gateF`). Elsewhere `farFn`: the larger of `|x|` and
`|y|` when it is above `2^27` times the other, else the program of `hypot_cr` without its fast path, called
cold.

The three roundings below the root give `r = S·(1 + e)²`, `|e| ≤ u`, so `√r` is within `u·h ≤ ulp(h)` of
`h = √S`, and rounds to within `2·ulp(h)` (`Mathri.F64.rn_two`).
-/
module

public import Mathri.Hypot.F64.Gate
public import Mathri.Hypot.F64.Far
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.Hypot.F64.CR.FastNErr
import Mathri.Hypot.SumReal
import Mathri.F64.Tight
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rsqrt.F64 (fRange fRange_spec)

set_option exponentiation.threshold 2000

/-- The kernel past the test of the arguments, `far` off the range. -/
def p1BodyIR (far : Fn2D) : Exp [.f64, .f64] .f64 :=
  -- r: [r, y, x]
  .note (.rem "hypot within 2 ulp: the root of the sum of the squares.") <|
  .let_ "r" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0)))
  (.note (.rem "In range for 2^-900 <= r < 2^1000 (one comparison of words).") <|
   .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x07b0000000000000#64))
      (.word 0x76c0000000000000#64)) true)
    (.sqrt64 (v# 0)) (far.plain "hypot_p1_far" (v# 2) (v# 1)))

/-- The program around `far`. -/
def p1FnOf (far : Fn2D) (name : String) : Fn2D := ⟨name,
  .note (.rem "One test on both words for |x|, |y| < 2^499, so that no square overflows.") <|
  .ite (.expect (.ult (.or (gateIR (v# 1)) (gateIR (v# 0))) (.word 0x8000000000000000#64)) true)
    (p1BodyIR far) (far.plain "hypot_p1_far" (v# 1) (v# 0))⟩

private theorem plain_eval {Γ : List Ty} (g : Fn2D) (name : String) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (g.plain name x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      g.run (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold Fn2D.plain; simp only [Exp.evalP, Env.pushT]; rfl

private theorem p1Body_eval (far : Fn2D) (x y : Binary64) :
    (p1BodyIR far).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      if fRange (nR x y) then nTh x y else far.run x y := by
  unfold p1BodyIR
  simp only [Exp.evalP, Env.get, plain_eval, decide_eq_true_eq]
  unfold nTh nR
  generalize x * x + y * y = r
  generalize far.run x y = z
  unfold fRange bits64
  exact if_congr Iff.rfl rfl rfl

private theorem p1FnOf_run (far : Fn2D) (name : String) (x y : Binary64) :
    (p1FnOf far name).run x y = gateF (fun x y => fRange (nR x y)) nTh far.run x y := by
  have e : ∀ (n : Note) (b c : Exp [.f64, .f64] .f64),
      (Exp.note n (.ite (.expect (.ult (.or (gateIR (v# 1)) (gateIR (v# 0)))
        (.word 0x8000000000000000#64)) true) b c)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      if nGate x y then b.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))
      else c.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
    fun _ _ _ => rfl
  have b : (p1FnOf far name).body =
      .note _ (.ite (.expect (.ult (.or (gateIR (v# 1)) (gateIR (v# 0))) (.word 0x8000000000000000#64)) true)
        (p1BodyIR far) (far.plain "hypot_p1_far" (v# 1) (v# 0))) := rfl
  rw [Fn2D.run, b, Exp.eval, e, p1Body_eval, plain_eval]
  simp only [Exp.evalP, Env.get]
  unfold gateF
  exact if_congr Iff.rfl rfl rfl

/-- The program. -/
def p1Fn (name : String) : Fn2D :=
  p1FnOf (farFn (crFn true "mathri_hypot_cr_core") (crSlowName true) "mathri_hypot_p1_far") name

/-- **The kernel** is within 2 ulp on the range. -/
theorem p1_ker {x y : Binary64} (h : fRange (nR x y)) :
    Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ Fin64 (nTh x y) ∧
      |val (nTh x y) - norm (val x) (val y)| ≤ 2 ^ (1 : ℤ) * ulp (norm (val x) (val y)) := by
  obtain ⟨fr, r1, r2⟩ := fRange_spec h
  obtain ⟨fx, fy, f1, f2⟩ := n_fin h
  have hA : 0 ≤ val x ^ 2 := sq_nonneg _
  have hB : 0 ≤ val y ^ 2 := sq_nonneg _
  have v1 : val (x * x) = Model.roundAt fmt (val x ^ 2) := by rw [mul_val f1, sq]
  have v2 : val (y * y) = Model.roundAt fmt (val y ^ 2) := by rw [mul_val f2, sq]
  have vr : val (nR x y) = Model.roundAt fmt (val (x * x) + val (y * y)) := add_val fr
  have e1 := roundAt_err (val x ^ 2)
  have e2 := roundAt_err (val y ^ 2)
  rw [← v1, abs_of_nonneg hA, u_val] at e1
  rw [← v2, abs_of_nonneg hB, u_val] at e2
  have p1 : 0 ≤ val (x * x) := v1 ▸ rn_ge onGrid_zero hA
  have p2 : 0 ≤ val (y * y) := v2 ▸ rn_ge onGrid_zero hB
  have hR0 : 0 < val (nR x y) := (two_zpow_pos _).trans_le r1
  -- the sum is normal: it rounds to at least `2^-900`
  have hz : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val (x * x) + val (y * y)| := by
    rw [abs_of_nonneg (add_nonneg p1 p2)]
    by_contra hc
    have g : OnGrid ((2 : ℝ) ^ (-1021 : ℤ)) := ⟨1, -1021, by norm_num, by norm_num, by norm_num⟩
    have h1 := rn_le g (not_le.1 hc).le
    rw [← vr] at h1
    exact absurd (r1.trans h1) (not_le.2 (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  have e3 := rn_tight hz
  rw [← vr] at e3
  have fT : Fin64 (nTh x y) := sqrt_fin fr hR0.le
  have vT : val (nTh x y) = Model.roundAt fmt (Real.sqrt (val (nR x y))) := sqrt_val fr hR0.le
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hηr : η * 2 ^ 170 ≤ 2 ^ (-900 : ℤ) := by norm_num [η]
  have e3' := (abs_le.1 e3).2
  rw [abs_of_nonneg (add_nonneg p1 p2)] at e3 e3'
  have hS : 8 * η ≤ 1 / 2 ^ 53 * (1 / 2 ^ 53) * (val x ^ 2 + val y ^ 2) := by
    have e1' := (abs_le.1 e1).2
    have e2' := (abs_le.1 e2).2
    generalize (2 : ℝ) ^ (-900 : ℤ) = q at r1 hηr
    generalize η = e at *
    have k : q ≤ 2 * (val x ^ 2 + val y ^ 2) + 4 * e := by
      linarith only [r1, e1', e2', e3', hη0, hA, hB]
    linarith only [k, hηr, hη0, hA, hB]
  have key := sqrt_sum_real hA hB (by norm_num) (by norm_num) hη0 e1 e2 (by
    rw [abs_of_nonneg (add_nonneg p1 p2)]
    refine e3.trans (le_of_eq ?_)
    congr 1; norm_num) hS
  have hS0 : 0 < val x ^ 2 + val y ^ 2 := by
    by_contra hc
    have h0 : val x ^ 2 + val y ^ 2 = 0 := le_antisymm (not_lt.1 hc) (add_nonneg hA hB)
    rw [h0, mul_zero] at hS
    have : 0 < η := two_zpow_pos _
    generalize η = e at *
    linarith only [hS, this]
  have hh : 0 < norm (val x) (val y) := Real.sqrt_pos.2 hS0
  refine ⟨fx, fy, hh, fT, ?_⟩
  change |_ - norm (val x) (val y)| ≤ _ * norm (val x) (val y) at key
  have hu := ulp_ge (norm (val x) (val y))
  rw [abs_of_pos hh, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [vT, zpow_one]
  exact rn_two (key.trans hu)

/-- **`hypot` within 2 ulp**, with no axiom. -/
theorem p1Fn_spec (name : String) : HypotSpec64 (p1Fn name).run 1 := by
  rw [p1Fn, show (p1FnOf _ name).run = _ from funext₂ (p1FnOf_run _ name)]
  refine gate_spec (fun x y h => p1_ker h) (farFn_spec (by norm_num) ?_ _ _)
  rw [crFn_run]; exact hypotCR_p true (by norm_num)

end Mathri.Hypot.F64
