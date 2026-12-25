/-
The larger part of `√z` in binary64 for any finite `z = ±x + iy` (`x, y ≥ 0`, not both 0), with
neither overflow nor underflow on the way: `x` and `y` are scaled by `c`, which is `2^119` where both
are below 1 and `2^-61` otherwise, and the root by `d`, with `2 c d² = 1`:

    d √(hypot(cx, cy) + cx) = √((hypot(x, y) + x)/2).

Scaling up is exact. Scaling down can round a tiny part, which is nothing to the sum. So the result
has the two roundings of the sum, halved by the root, and that of the root itself: within `2U`
(`tF_near`), `U` a little above `2^-53`.
-/
module

public import Mathri.Complex.Sqrt.Parts
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.Ovf
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)
open Hypot (norm)

/-- `2^119` or `2^-61`. -/
def cF (s : Bool) : Binary64 :=
  if s then ExecFloat.Binary.ofNatBits 0x4760000000000000
  else ExecFloat.Binary.ofNatBits 0x3c20000000000000
/-- `2^-60` or `2^30`. -/
def dF (s : Bool) : Binary64 :=
  if s then ExecFloat.Binary.ofNatBits 0x3c30000000000000
  else ExecFloat.Binary.ofNatBits 0x41d0000000000000

noncomputable def cR (s : Bool) : ℝ := if s then 2 ^ 119 else 1 / 2 ^ 61
noncomputable def dR (s : Bool) : ℝ := if s then 1 / 2 ^ 60 else 2 ^ 30

/-- Which scale fits `x, y ≥ 0`. -/
def ScOk (s : Bool) (x y : ℝ) : Prop := if s then x < 1 ∧ y < 1 else 1 ≤ x ∨ 1 ≤ y

/-- `hypot(cx, cy)`. -/
def hF (h : Fn2D) (X Y : Binary64) (s : Bool) : Binary64 := h.run (X * cF s) (Y * cF s)

/-- The larger part of the root. -/
def tF (h : Fn2D) (X Y : Binary64) (s : Bool) : Binary64 :=
  abs64F (ExecFloat.Binary.sqrt (hF h X Y s + X * cF s) * dF s)

theorem cR_pos (s : Bool) : 0 < cR s := by cases s <;> unfold cR <;> norm_num
theorem dR_pos (s : Bool) : 0 < dR s := by cases s <;> unfold dR <;> norm_num

theorem cd_eq (s : Bool) : 2 * cR s * dR s ^ 2 = 1 := by cases s <;> unfold cR dR <;> norm_num

theorem cF_spec (s : Bool) : Fin64 (cF s) ∧ val (cF s) = cR s := by
  cases s
  · have := F64.of_decodes (w := 0x3c20000000000000) (q := 1 / 2 ^ 61) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by unfold cR; norm_num)⟩
  · have := F64.of_decodes (w := 0x4760000000000000) (q := 2 ^ 119) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by unfold cR; norm_num)⟩

theorem dF_spec (s : Bool) : Fin64 (dF s) ∧ val (dF s) = dR s := by
  cases s
  · have := F64.of_decodes (w := 0x41d0000000000000) (q := 2 ^ 30) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by unfold dR; norm_num)⟩
  · have := F64.of_decodes (w := 0x3c30000000000000) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨this.1, this.2.trans (by unfold dR; norm_num)⟩

theorem cR_zpow (s : Bool) : cR s = 2 ^ (if s then 119 else -61 : ℤ) := by
  cases s <;> unfold cR <;> norm_num
theorem dR_zpow (s : Bool) : dR s = 2 ^ (if s then -60 else 30 : ℤ) := by
  cases s <;> unfold dR <;> norm_num

/-- A nonzero binary64 is at least the least subnormal. -/
theorem val_ge {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) : (2 : ℝ) ^ (-1074 : ℤ) ≤ |val x| := by
  obtain ⟨m, e, h, -, he⟩ := F64.onGrid_val hx
  have hm : m ≠ 0 := by rintro rfl; rw [h] at h0; simp at h0
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
  rw [h, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans
    (le_mul_of_one_le_left (zpow_pos (by norm_num) e).le h1)

theorem val_lt {x : Binary64} (hx : Fin64 x) : |val x| < 2 ^ 1024 :=
  (F64.abs_val_le_max hx).trans_lt F64.max_lt_two_1024

/-- Rounding is exact on what a power of two makes of a normal product, and moves a tiny one by at
most half the least subnormal. -/
theorem rn_scale {v : ℝ} (hv : F64.OnGrid v) (k : ℤ) :
    |Formats.BinaryInterchange.Model.roundAt F64.fmt (v * 2 ^ k) - v * 2 ^ k| ≤ 2 ^ (-1074 : ℤ) ∧
    (0 ≤ k → Formats.BinaryInterchange.Model.roundAt F64.fmt (v * 2 ^ k) = v * 2 ^ k) := by
  obtain ⟨m, e, h, hm, he⟩ := hv
  have e1 : v * 2 ^ k = m * 2 ^ (e + k) := by rw [h, mul_assoc, ← zpow_add₀ (by norm_num)]
  have key : -1074 ≤ e + k →
      Formats.BinaryInterchange.Model.roundAt F64.fmt (v * 2 ^ k) = v * 2 ^ k := fun h' => by
    rw [e1]; exact F64.roundAt_of_onGrid ⟨m, e + k, rfl, hm, h'⟩
  refine ⟨?_, fun h0 => key (by omega)⟩
  by_cases h' : -1074 ≤ e + k
  · rw [key h', sub_self, abs_zero]; positivity
  · have h1 : |v * 2 ^ k| ≤ 2 ^ (-1022 : ℤ) := by
      rw [e1, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (e + k)), ← Int.cast_abs]
      calc ((|m| : ℤ) : ℝ) * 2 ^ (e + k) ≤ 2 ^ (53 : ℤ) * 2 ^ (-1075 : ℤ) := by
            refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
              (by positivity)
            exact_mod_cast hm.le
        _ = 2 ^ (-1022 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
    refine (F64.round_err _).trans ?_
    unfold F64.u F64.η
    refine (add_le_add_left (mul_le_mul_of_nonneg_left h1 (by positivity)) _).trans ?_
    rw [show (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-1075 : ℤ) + 2 ^ (-1075 : ℤ) by
      rw [← two_mul, ← zpow_one_add₀ (by norm_num)]; norm_num]
    refine add_le_add_left (le_of_eq ?_) _
    rw [← zpow_add₀ (by norm_num)]; norm_num

theorem norm_lip (a b x y : ℝ) : |norm a b - norm x y| ≤ |a - x| + |b - y| := by
  rw [← norm_eq, ← norm_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have := Complex.norm_le_abs_re_add_abs_im ((⟨a, b⟩ : ℂ) - ⟨x, y⟩)
  simpa using this

theorem norm_le_add (x y : ℝ) : norm x y ≤ |x| + |y| := by
  have := norm_lip x y 0 0
  have h0 : norm 0 0 = 0 := by unfold Hypot.norm; simp
  rw [h0, sub_zero, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this

/-- The square root halves a relative error of `2U`. -/
theorem sqrt_half {v : Binary64} {r : ℝ} {b : ℕ} (h : Nr 2 b v r) (hb : b ≤ 1000) :
    Rel (ExecFloat.Binary.sqrt v) (√r) (2 * U) := by
  have hv := h.val_nn (by norm_num)
  have hU : U = 1048577 / 2 ^ 73 := rfl
  have hk : |√(val v) - √r| ≤ (U + 1 / 2 ^ 90) * |√r| := by
    have h1 := h.rel.2
    push_cast at h1
    have hr := h.nn
    rw [abs_of_nonneg hr] at h1
    rw [abs_of_nonneg (Real.sqrt_nonneg r)]
    have e1 := Real.mul_self_sqrt hv
    have e2 := Real.mul_self_sqrt hr
    have p := Real.sqrt_nonneg (val v)
    have q := Real.sqrt_nonneg r
    generalize √(val v) = a at *
    generalize √r = c at *
    rw [← e1, ← e2] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have hcc := mul_nonneg q q
    rw [hU] at *
    rw [abs_le]
    constructor
    · by_contra hc
      have ha : a < c * (1 - (1048577 / 2 ^ 73 + 1 / 2 ^ 90)) := by linarith
      have := mul_self_lt_mul_self p ha
      nlinarith only [this, h2, hcc]
    · by_contra hc
      have ha : c * (1 + (1048577 / 2 ^ 73 + 1 / 2 ^ 90)) < a := by linarith
      have := mul_self_lt_mul_self (mul_nonneg q (by norm_num)) ha
      nlinarith only [this, h3, hcc]
  refine .of_op (z := √(val v)) (by rw [hU]; norm_num) hk ((h.rg.sqrt h.nn).nml hb)
    (fun _ => ⟨F64.sqrt_fin h.rel.1 hv, F64.sqrt_val h.rel.1 hv⟩) ?_
  rw [hU]; norm_num

end Mathri.Complex
