/-
A binary32 product past the overflow threshold is an infinity, with the sign of the exact product, and a
product with a NaN is a NaN. In round-to-nearest.
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.Special
import Mathri.F64.Cvt
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The sign of a nonzero dyadic. -/
private theorem dyadic_neg (d : FloatLib.Numerics.Dyadic) (h : d.toReal ≠ 0) :
    d.negative = decide (d.toReal < 0) := by
  rcases d with ⟨s, m, e⟩
  have hm : (0 : ℝ) ≤ (m : ℝ) * 2 ^ e := mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
  cases s
  · refine (decide_eq_false ?_).symm
    simp only [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.cast_signedSignificand, Bool.false_eq_true, ite_false, not_lt]
    linarith only [hm]
  · refine (decide_eq_true ?_).symm
    simp only [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.cast_signedSignificand, ite_true] at h ⊢
    refine lt_of_le_of_ne ?_ h
    linarith only [hm]

/-- A product from `2^128` up, in absolute value, is the overflow of its sign. -/
theorem mul_ovf {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (h : 2 ^ 128 ≤ |val a * val b|) :
    a * b = if val a * val b < 0 then ninf32 else inf32 := by
  obtain ⟨dx, hdx⟩ := Model.exists_toDyadic?_of_isFinite ha
  obtain ⟨dy, hdy⟩ := Model.exists_toDyadic?_of_isFinite hb
  have vx : val a = dx.toReal := by unfold val; exact (Model.toReal_eq _).trans (by rw [hdx])
  have vy : val b = dy.toReal := by unfold val; exact (Model.toReal_eq _).trans (by rw [hdy])
  have hne : val a * val b ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h; norm_num at h
  have hx0 : dx.significand ≠ 0 := by
    intro h0; apply hne; rw [vx]; simp [FloatLib.Numerics.Dyadic.toReal, h0]
  have hy0 : dy.significand ≠ 0 := by
    intro h0; apply hne; rw [vy]; simp [FloatLib.Numerics.Dyadic.toReal, h0]
  set d : FloatLib.Numerics.Dyadic := { negative := Bool.xor dx.negative dy.negative
                                        significand := dx.significand * dy.significand
                                        exponent := dx.exponent + dy.exponent } with hd
  have hm : Model.mul (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b) = Model.roundDyadic fmt d := by
    simp [Model.Proof.mul_eq_spec, Model.Spec.mul, hdx, hdy, hx0, hy0, hd]
    rfl
  have hv : d.toReal = val a * val b := by
    rw [hd, vx, vy]
    rcases dx with ⟨s1, m1, e1⟩
    rcases dy with ⟨s2, m2, e2⟩
    simp only [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.cast_signedSignificand,
      zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), Nat.cast_mul]
    cases s1 <;> cases s2 <;> simp <;> ring
  have hbig : ¬ |Model.roundAt fmt d.toReal| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [hv]
    rcases le_or_gt 0 (val a * val b) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact fun hle => F64.round32_gt_max (le_trans (by norm_num) h) ((le_abs_self _).trans hle)
    · rw [abs_of_neg h0] at h
      refine fun hle => F64.round32_gt_max (le_trans (by norm_num) h) ?_
      rw [Model.roundAt_neg_nearest]; exact (neg_le_abs _).trans hle
  have ho : Model.roundDyadic fmt d = Model.nativeOverflow fmt d.negative := (Model.roundDyadic_spec fmt d).2 (by
    rw [posMax_eq] at hbig ⊢; norm_num at hbig ⊢; exact hbig)
  have e : a * b = ExecFloat.Binary.ofModel (Model.nativeOverflow fmt d.negative) := by
    rw [← ho, ← hm]; rfl
  rw [e, dyadic_neg d (by rw [hv]; exact hne), hv]
  by_cases h0 : val a * val b < 0
  · rw [decide_eq_true h0, ite_eq_left h0]; rfl
  · rw [decide_eq_false h0, ite_eq_right h0]; rfl

/-- A NaN times anything. -/
theorem nan_mul {a : Binary32} (b : Binary32) (h : ExecFloat.Binary.isNaN a = true) :
    ExecFloat.Binary.isNaN (a * b) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hMul]
  exact Model.isNaN_mul_of_isNaN (Or.inl h) _

end Mathri.F32
