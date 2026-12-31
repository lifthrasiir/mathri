/-
`log(th + tl)` in every rounding mode (`lnDDM`): `Mathri.Asinh.lnAddM` on `th` and
`c = RM(tl/th)`, as `Mathri.Asinh.lnDD` in round-to-nearest. `lnDDM_spec`: in a directed mode,
faithful against `log T` for a `T` within `T/2^90` of `th + tl`, `1 ≤ th ≤ 2^60`,
`|tl| ≤ th/2^47` and `log th ≥ 2^-27`: `log th + c` is within `2^-88` of `log T`
(`lnDDM_real`).
-/
module

public import Mathri.Asinh.F64.AnyMode.LnAdd
public import Mathri.Asinh.F64.Kernel
import Mathri.Asinh.F64.Core
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log(th + tl)` in the mode `m`. -/
noncomputable def lnDDM (m : Mode) (W : L64Words) (th tl : Binary64) : Binary64 :=
  lnAddM m W th (ExecFloat.Binary.div tl th m)

theorem lnDDIR_evalM (W : L64Words) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (th tl : Binary64) (ρ : Env Γ) :
    (lnDDIR (lnAddMIR W)).evalM m pool (.cons th (.cons tl ρ)) = lnDDM m W th tl := by
  simp only [lnDDIR, Exp.evalM, Env.get, lnDDM, lnAddMIR_evalM]

/-- `log(1 + ε)` within `2ε²` of `ε`. -/
private theorem log1p_sq' {ε : ℝ} (h : |ε| ≤ 1 / 2) : |Real.log (1 + ε) - ε| ≤ 2 * ε ^ 2 := by
  have k := Real.abs_log_sub_add_sum_range_le (x := -ε) (by rw [abs_neg]; linarith only [h]) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at k
  norm_num at k
  have hε := abs_nonneg ε
  have h2 : ε ^ 2 / (1 - |ε|) ≤ 2 * ε ^ 2 := by
    rw [div_le_iff₀ (by linarith only [h])]
    have := sq_nonneg ε
    nlinarith only [this, h, hε]
  rw [show Real.log (1 + ε) - ε = -ε + Real.log (1 + ε) by ring]
  linarith only [k, h2]

/-- **`log th + c` against `log T`**, on real numbers. -/
theorem lnDDM_real {th tl c T : ℝ} (h1 : 1 ≤ th) (htl : |tl| ≤ th / 2 ^ 47)
    (hc : |c - tl / th| ≤ 1 / 2 ^ 52 * |tl / th| + 1 / 2 ^ 199) (hT : |th + tl - T| ≤ T / 2 ^ 90) :
    |Real.log th + c - Real.log T| ≤ 1 / 2 ^ 88 ∧ |c| ≤ 102 / 100 / 2 ^ 47 := by
  have hth : 0 < th := by linarith only [h1]
  set ε := tl / th with hεd
  have hε : |ε| ≤ 1 / 2 ^ 47 := by
    rw [hεd, abs_div, abs_of_pos hth, div_le_iff₀ hth]; linarith only [htl]
  obtain ⟨e1, e2⟩ := abs_le.1 hε
  have hX : th + tl = th * (1 + ε) := by rw [hεd]; field_simp
  have h1ε : 0 < 1 + ε := by linarith only [e1]
  have hXp : 0 < th + tl := by rw [hX]; exact mul_pos hth h1ε
  obtain ⟨t1, t2⟩ := abs_le.1 hT
  have hT0 : 0 < T := by
    by_contra h; push Not at h
    have : th + tl ≤ 0 := by linarith only [t2, h]
    linarith only [this, hXp]
  have kT : |Real.log (th + tl) - Real.log T| ≤ 1 / 2 ^ 89 := by
    have hTX : T ≤ 2 * (th + tl) := by linarith only [t1, hT0]
    refine abs_log_sub_le' hXp hT0 ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      linarith only [t1, t2, hTX, hT0]
  have e2' : Real.log (th + tl) = Real.log th + Real.log (1 + ε) := by
    rw [hX, Real.log_mul hth.ne' h1ε.ne']
  have k := log1p_sq' (hε.trans (by norm_num))
  have hsq : 2 * ε ^ 2 ≤ 2 / 2 ^ 94 := by
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg ε) hε 2
    norm_num at this ⊢; linarith only [this]
  have ec : |c - ε| ≤ 1 / 2 ^ 98 := by
    have := mul_le_mul_of_nonneg_left hε (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hc, this]
  refine ⟨?_, ?_⟩
  · have e : Real.log th + c - Real.log T = (Real.log (th + tl) - Real.log T) + (c - ε) -
        (Real.log (1 + ε) - ε) := by rw [e2']; ring
    rw [e]
    have a1 := abs_sub ((Real.log (th + tl) - Real.log T) + (c - ε)) (Real.log (1 + ε) - ε)
    have a2 := abs_add_le (Real.log (th + tl) - Real.log T) (c - ε)
    linarith only [a1, a2, kT, ec, k, hsq]
  · have := abs_add_le ε (c - ε); rw [add_sub_cancel] at this
    linarith only [this, hε, ec]

set_option maxHeartbeats 1000000 in
/-- **`log(th + tl)` in a directed mode**, within the selected grade against `log T`. -/
theorem lnDDM_sum (quick : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {th tl : Binary64} (fth : Fin64 th)
    (ftl : Fin64 tl) (h1 : 1 ≤ val th) (htl : |val tl| ≤ val th / 2 ^ 47)
    (hL : 1 / 2 ^ 27 ≤ Real.log (val th)) {T : ℝ} (hT : |val th + val tl - T| ≤ T / 2 ^ 90) :
    Fin64 (lnSumM quick m W th (ExecFloat.Binary.div tl th m)) ∧
      |val (lnSumM quick m W th (ExecFloat.Binary.div tl th m)) - Real.log T| ≤
        2 ^ lnGrade quick * ulp (Real.log T) := by
  have hth : 0 < val th := by linarith only [h1]
  have hε : |val tl / val th| ≤ 1 / 2 ^ 47 := by
    rw [abs_div, abs_of_pos hth, div_le_iff₀ hth]; linarith only [htl]
  obtain ⟨fc, ec⟩ := divM_err m ftl fth hth.ne' (hε.trans (by norm_num))
  have ec' := Mathri.Exp2.weakM ec
  rw [show (1 : ℝ) / 4503599627370496 = 1 / 2 ^ 52 by norm_num] at ec'
  obtain ⟨k1, k2⟩ := lnDDM_real h1 htl ec' hT
  have hLT : 1 / 2 ^ 28 ≤ Real.log T := by
    have := abs_le.1 k1; linarith only [this.1, this.2, hL, k2, abs_le.1 k2]
  refine lnSumM_spec quick hI hP htab2 hm fth h1 fc (le_trans (by norm_num) hL)
    (le_trans k2 (by linarith only [hL])) ?_
  rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hLT)]
  linarith only [k1, hLT]

/-- **`log(th + tl)` in a directed mode**, faithful against `log T`. -/
theorem lnDDM_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {th tl : Binary64} (fth : Fin64 th)
    (ftl : Fin64 tl) (h1 : 1 ≤ val th) (htl : |val tl| ≤ val th / 2 ^ 47)
    (hL : 1 / 2 ^ 27 ≤ Real.log (val th)) {T : ℝ} (hT : |val th + val tl - T| ≤ T / 2 ^ 90) :
    Fin64 (lnDDM m W th tl) ∧ |val (lnDDM m W th tl) - Real.log T| ≤ ulp (Real.log T) := by
  simpa only [lnDDM, lnAddM, lnGrade, Bool.false_eq_true, ↓reduceIte, zpow_zero, one_mul] using
    lnDDM_sum false hI hP htab2 hm fth ftl h1 htl hL hT

end Mathri.Asinh
