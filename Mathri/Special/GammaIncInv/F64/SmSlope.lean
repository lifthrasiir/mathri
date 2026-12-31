/-
The slope of the residual (`slopeT`) for `a ≤ 1`: `a·e^(-x)/Γ(a + 1)` or `a/Γ(a + 1)` over the factor.
-/
module

public import Mathri.Special.GammaIncInv.F64.SlopeOk
public import Mathri.Special.GammaIncInv.F64.SmFrac
public import Mathri.Sinh.F64.Spec
import Mathri.Special.GammaInc.ExpLast
import Mathri.Special.F64.PairMul
import Mathri.Special.GammaInc.SmallB
import Mathri.Special.GammaInc.SmallPQ
import Mathri.Special.GammaInc.F64.Cert.Small
import Mathri.Special.GammaInc.SmallR
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

private theorem c200 : Fin64 (d64 5507902344274116608) ∧ val (d64 5507902344274116608) = 2 ^ 200 := by
  have := of_decodes (w := 5507902344274116608) (q := 2 ^ 200) (by decide +kernel); push_cast at this; exact this
private theorem cm200 : Fin64 (d64 3706462493325918208) ∧ val (d64 3706462493325918208) = 1 / 2 ^ 200 := by
  have := of_decodes (w := 3706462493325918208) (q := 1 / 2 ^ 200) (by decide +kernel); push_cast at this; exact this

/-- `e^(-x)` for `0 ≤ x ≤ 1`, as `slopeT` has it. -/
def exT (K : Ker64) (nx : Binary64) : Binary64 := (((K (-nx)).1 + (K (-nx)).2.1) * scT (K (-nx)).2.2) * d64 3706462493325918208

theorem exT_ok {K : Ker64} (hK : ChKerGood K) {nx : Binary64} (fx : Fin64 nx) (x0 : 0 ≤ val nx) (x1 : val nx ≤ 1) :
    Fin64 (exT K nx) ∧ |val (exT K nx) - Real.exp (-val nx)| ≤ 4 / 2 ^ 53 * Real.exp (-val nx) := by
  have l0 := Mathri.Real.log2_pos
  have l1 := Mathri.Real.log2_gt
  have fm := neg_fin fx
  have vm := val_neg fx
  obtain ⟨j, T, ft, ff, t0, t1, hE, e2, hf, fC, vC⟩ := expC_spec (n := 200) hK c200.1 (by rw [c200.2]; norm_cast) (by norm_num) fm (by rw [vm]; linarith only [x1, l1]) (by rw [vm]; linarith only [x0, l1])
    (by rw [vm]; push_cast; linarith only [x1, l1]) (by rw [vm]; push_cast; linarith only [x0, l1, Real.log_two_lt_d9])
  have T0 : 0 < T := by linarith only [t0]
  rw [vm] at hE
  unfold exT
  change Fin64 (scT (K (-nx)).2.2) at fC
  change val (scT (K (-nx)).2.2) = _ at vC
  generalize scT (K (-nx)).2.2 = C at *
  generalize (K (-nx)).1 = t at *
  generalize (K (-nx)).2.1 = l at *
  have b : ∀ {z Z δ : ℝ}, |z - Z| ≤ δ * Z → δ ≤ 1 → 0 < Z → Z ≤ 2 ^ 300 → |z| ≤ 2 ^ 1000 := fun {z Z δ} h h1 h0 h2 => by
    have := abs_add_le (z - Z) Z
    rw [sub_add_cancel, abs_of_pos h0] at this
    have k := mul_le_mul_of_nonneg_right h1 h0.le
    have e : (2 : ℝ) * 2 ^ 300 ≤ 2 ^ 1000 := by norm_num
    linarith only [this, h, k, h2, e]
  obtain ⟨f1, -, r1⟩ := op_add ft ff (b e2 (by norm_num) T0 (t1.trans (by norm_num)))
  have k1 := rnd_rel (le_trans (by norm_num) t0) e2 (by norm_num) r1
  have ex0 := Real.exp_pos (-val nx)
  have ex1 : Real.exp (-val nx) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [x0])
  have ex2 : 1 / 4 ≤ Real.exp (-val nx) := by
    have := Real.exp_le_exp.2 (by linarith only [x1] : -1 ≤ -val nx)
    refine le_trans ?_ this
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have C0 : 0 < val C := by rw [vC]; positivity
  have eC : T * val C = 2 ^ 200 * Real.exp (-val nx) := by
    rw [vC, zpow_add₀ (by norm_num), ← hE]; simp only [zpow_ofNat]; ring
  have k2 : |val (t + l) * val C - 2 ^ 200 * Real.exp (-val nx)| ≤ (44 / 2 ^ 69 + 102 / 100 / 2 ^ 53) * (2 ^ 200 * Real.exp (-val nx)) := by
    rw [← eC, ← sub_mul, abs_mul, abs_of_pos C0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right k1 C0.le
  have Y1 : (2 : ℝ) ^ 200 * Real.exp (-val nx) ≤ 2 ^ 300 := (mul_le_of_le_one_right (by positivity) ex1).trans (by norm_num)
  have Y0 : (1 : ℝ) / 2 ^ 900 ≤ 2 ^ 200 * Real.exp (-val nx) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left ex2 (by positivity : (0 : ℝ) ≤ 2 ^ 200))
  obtain ⟨f2, -, r2⟩ := op_mul f1 fC (b k2 (by norm_num) (by positivity) Y1)
  have k3 := rnd_rel Y0 k2 (by norm_num) r2
  have k4 : |val ((t + l) * C) * val (d64 3706462493325918208) - Real.exp (-val nx)| ≤ (44 / 2 ^ 69 + 102 / 100 / 2 ^ 53 + 102 / 100 / 2 ^ 53) * Real.exp (-val nx) := by
    rw [cm200.2, show val ((t + l) * C) * (1 / 2 ^ 200) - Real.exp (-val nx) = (val ((t + l) * C) - 2 ^ 200 * Real.exp (-val nx)) * (1 / 2 ^ 200) by field_simp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 200)]
    refine (mul_le_mul_of_nonneg_right k3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  obtain ⟨f3, -, r3⟩ := op_mul f2 cm200.1 (b k4 (by norm_num) ex0 (ex1.trans (by norm_num)))
  exact ⟨f3, (rnd_rel (le_trans (by norm_num) ex2) k4 (by norm_num) r3).trans (mul_le_mul_of_nonneg_right (by norm_num) ex0.le)⟩

/-- The slope's shape for `a < 1`. -/
theorem slopeT_sm (f : Bool) (K : Ker64) (a ia sa x fh : Binary64) (r : BitVec 32) (gt : Bool) :
    slopeT f K a ia sa x fh r true gt = if gt = true then -(dpT f 0#32 a * (a * exT K (if gt = true then d64 0 else x)) / fh) else dpT f 0#32 a * (a * exT K (if gt = true then d64 0 else x)) / fh := by
  unfold slopeT
  simp only [bnd_one, ite_true]
  rfl

/-- The exponent for `a ≤ 1`. -/
noncomputable def wS (c : Bool) (a x : ℝ) : ℝ := if c = true then x - a * Real.log x else -(a * Real.log x)

/-- The slope's closed form. -/
theorem slp_sm (c : Bool) {a x : ℝ} (a0 : 0 < a) (x0 : 0 < x) :
    |slp c a x| * (Real.exp (wS c a x) * pqR c a x) = 1 / Real.Gamma (a + 1) * (a * Real.exp (-(if c = true then 0 else x))) := by
  have P := pqR_pos c a0 x0
  rw [abs_slp c a0 x0, xdens_sm a0 x0]
  have e : Real.exp (-(x - a * Real.log x)) * Real.exp (wS c a x) = Real.exp (-(if c = true then 0 else x)) := by
    rw [← Real.exp_add]; congr 1; unfold wS; split_ifs <;> ring
  rw [← e]; field_simp

/-- **The slope for `a ≤ 1`.** -/
theorem slopeT_small (f : Bool) {K : Ker64} (hK : ChKerGood K) {a ia sa x fh : Binary64} {r : BitVec 32} (c : Bool) (fa : Fin64 a) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1) (fx : Fin64 x) (x0 : 0 < val x)
    (x1 : c = false → val x ≤ 1) (h1 : Fin64 fh) (h2 : |val fh - Real.exp (wS c (val a) (val x)) * pqR c (val a) (val x)| ≤ 1 / 2 ^ 48 * (Real.exp (wS c (val a) (val x)) * pqR c (val a) (val x)))
    (h3 : 1 / 2 ^ 480 ≤ Real.exp (wS c (val a) (val x)) * pqR c (val a) (val x)) (h4 : Real.exp (wS c (val a) (val x)) * pqR c (val a) (val x) ≤ 5) :
    Fin64 (slopeT f K a ia sa x fh r true c) ∧ |val (slopeT f K a ia sa x fh r true c) - slp c (val a) (val x)| ≤ 1 / 2 ^ 46 * |slp c (val a) (val x)| := by
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨g1, g2⟩ := dpT_small f fa ap a1
  have X : Fin64 (if c = true then d64 0 else x) ∧ val (if c = true then d64 0 else x) = (if c = true then 0 else val x) := by
    cases c
    · exact ⟨fx, rfl⟩
    · exact zero_val
  have X0 : 0 ≤ (if c = true then 0 else val x) ∧ (if c = true then 0 else val x) ≤ 1 := by
    cases c
    · exact ⟨x0.le, x1 rfl⟩
    · exact ⟨le_refl _, zero_le_one⟩
  obtain ⟨e1, e2⟩ := exT_ok hK X.1 (by rw [X.2]; exact X0.1) (by rw [X.2]; exact X0.2)
  rw [X.2] at e2
  rw [slopeT_sm]
  generalize exT K (if c = true then d64 0 else x) = ex at *
  have ex0 := Real.exp_pos (-(if c = true then 0 else val x))
  have ex1 : Real.exp (-(if c = true then 0 else val x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [X0.1])
  have ex2 : 1 / 4 ≤ Real.exp (-(if c = true then 0 else val x)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (by linarith only [X0.2] : -1 ≤ -(if c = true then 0 else val x)))
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have S := slp_sm c ap x0
  generalize Real.exp (-(if c = true then 0 else val x)) = Y at *
  have F0 : 0 < val a * Y := mul_pos ap ex0
  have F1 : 1 / 2 ^ 470 ≤ val a * Y := le_trans (by norm_num) (mul_le_mul a0 ex2 (by norm_num) ap.le)
  have F2 : val a * Y ≤ 1 := (mul_le_mul a1 ex1 ex0.le zero_le_one).trans_eq (one_mul 1)
  have k : |val a * val ex - val a * Y| ≤ 4 / 2 ^ 53 * (val a * Y) := by
    rw [← mul_sub, abs_mul, abs_of_pos ap]
    have := mul_le_mul_of_nonneg_left e2 ap.le; linarith only [this]
  obtain ⟨m1, -, m2⟩ := op_mul fa e1 (by
    have := abs_add_le (val a * val ex - val a * Y) (val a * Y)
    rw [sub_add_cancel, abs_of_pos F0] at this
    norm_num at *; linarith only [this, k, F2, F0])
  have m3 := (rnd_rel (le_trans (by norm_num) F1) k (by norm_num) m2).trans (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (8 : ℝ) / 2 ^ 53) F0.le)
  have Gp := Real.Gamma_pos_of_pos (show 0 < val a + 1 by linarith only [ap])
  have G1 := Gamma_le_one' ap.le a1
  have R := SC.c_range Small.sc_ok (t := 4 * val a - 2) (by linarith only [ap]) (by linarith only [a1])
  have N := SC.norm Small.sc_ok (t := 4 * val a - 2) (by linarith only [ap]) (by linarith only [a1])
  rw [show (2 + (4 * val a - 2)) / 4 = val a by ring] at N
  have d0 : 1 / 4 ≤ 1 / Real.Gamma (val a + 1) := by rw [le_div_iff₀ Gp]; linarith only [G1]
  have d1 : 1 / Real.Gamma (val a + 1) ≤ 4 := by
    rw [div_le_iff₀ Gp]
    have n := (abs_le.1 N).1
    have m := mul_le_mul_of_nonneg_right R.2 Gp.le
    norm_num at n; linarith only [n, m, a1]
  obtain ⟨q1, q2⟩ := slp_quo g1 m1 h1 g2 m3 h2 d0 d1 F1 (F2.trans (by norm_num)) h3 h4
  rw [← S, mul_div_assoc, div_self (lt_of_lt_of_le (by positivity) h3).ne', mul_one] at q2
  have P := pqR_pos c ap x0
  have XX := mul_pos x0 (dens_pos ap x0)
  generalize dpT f 0#32 a * (a * ex) / fh = g at *
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    have e : slp false (val a) (val x) = |slp false (val a) (val x)| := by rw [abs_slp false ap x0, slp]; simp
    refine ⟨q1, ?_⟩; rw [← e] at q2; rw [← e]; exact q2
  · simp only [ite_true]
    have e : slp true (val a) (val x) = -|slp true (val a) (val x)| := by rw [abs_slp true ap x0, slp]; simp [neg_div]
    refine ⟨neg_fin q1, ?_⟩
    rw [val_neg q1, e, abs_neg, abs_abs, ← abs_neg, show -(-val g - -|slp true (val a) (val x)|) = val g - |slp true (val a) (val x)| by ring]
    exact q2

end Mathri.Special.GammaIncInv.F64
