/-
Zeros, infinities and NaNs in the products of the complex `sinh` family, beside the tests
of `Mathri.Complex.Word`: a zero times a positive value is that zero, an infinity times a nonzero value the
infinity of the product's sign, and `rnd` and `ext` keep zeros, infinities and NaNs.
-/
module

public import Mathri.Complex.Basic
public import Mathri.Complex.Word
import Mathri.F32.Class
import Mathri.F64.Class
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Saturating

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val rndF extF inf64 ninf64 zero64)

/-- `-0` in binary64. -/
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000
/-- `-0` in binary32. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-! ## Classes -/

theorem eq_zero32 {x : Binary32} (hx : F32.Fin32 x) (h : F32.val x = 0) :
    x = F32.zero32 ∨ x = nzero32 := by
  have h1 := F32.word_zero hx h
  have h2 := F32.bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000)
    with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl

theorem eq_zero64 {x : Binary64} (hx : Fin64 x) (h : val x = 0) : x = zero64 ∨ x = nzero64 := by
  have h1 := F64.word_zero hx h
  have h2 := F64.toNatBits_lt64 x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
    ExecFloat.Binary.toNatBits x = 0x8000000000000000) with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl

theorem inf_or_nan32 {x : Binary32} (hx : ¬ F32.Fin32 x) : Inf32 x ∨ NaN32 x := by
  rcases Mathri.IR.class32 x with h | h | h | h
  exacts [absurd h hx, .inl (.inl h), .inl (.inr h), .inr h]

theorem inf_or_nan64 {x : Binary64} (hx : ¬ Fin64 x) : Inf64 x ∨ NaN64 x := by
  rcases Mathri.IR.class64 x with h | h | h | h
  exacts [absurd h hx, .inl (.inl h), .inl (.inr h), .inr h]

theorem not_fin_inf32 {x : Binary32} (h : Inf32 x) : ¬ F32.Fin32 x := by
  rcases h with rfl | rfl <;> decide

theorem not_fin_inf64 {x : Binary64} (h : Inf64 x) : ¬ Fin64 x := by
  rcases h with rfl | rfl <;> decide

/-! ## NaN -/

theorem nan_mul {a b : Binary64} (h : NaN64 a ∨ NaN64 b) : NaN64 (a * b) := by
  unfold NaN64 ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hMul]
  exact Model.isNaN_mul_of_isNaN h

theorem nan_sub {a b : Binary64} (h : NaN64 a ∨ NaN64 b) : NaN64 (a - b) := by
  unfold NaN64 ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hSub]
  exact Model.isNaN_sub_of_isNaN h

theorem nan_sub32 {a b : Binary32} (h : NaN32 a ∨ NaN32 b) : NaN32 (a - b) := by
  unfold NaN32 ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hSub]
  exact Model.isNaN_sub_of_isNaN h

theorem nan_mul32 {a b : Binary32} (h : NaN32 a ∨ NaN32 b) : NaN32 (a * b) := by
  unfold NaN32 ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hMul]
  exact Model.isNaN_mul_of_isNaN h

/-- `y - y` is a NaN for an infinity or a NaN. -/
theorem nan_self_sub32 {y : Binary32} (h : ¬ F32.Fin32 y) : NaN32 (y - y) := by
  rcases inf_or_nan32 h with (rfl | rfl) | h
  · unfold NaN32; decide
  · unfold NaN32; decide
  · exact nan_sub32 (.inl h)

theorem nan_self_sub64 {y : Binary64} (h : ¬ Fin64 y) : NaN64 (y - y) := by
  rcases inf_or_nan64 h with (rfl | rfl) | h
  · unfold NaN64; decide
  · unfold NaN64; decide
  · exact nan_sub (.inl h)

theorem nan_rnd {a : Binary64} (h : NaN64 a) : NaN32 (rndF a) := by
  exact (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h)

theorem nan_ext {a : Binary32} (h : NaN32 a) : NaN64 (extF a) := by
  exact (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h)

/-! ## Zeros -/

theorem dyadic_neg_iff (d : FloatLib.Numerics.Dyadic) (h : d.toReal ≠ 0) :
    d.negative = decide (d.toReal < 0) := by
  rcases d with ⟨s, m, e⟩
  have hp : (0 : ℝ) ≤ (m : ℝ) * 2 ^ e := mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
  cases s
  · simp only [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.cast_signedSignificand,
      Bool.false_eq_true, ite_false]
    exact (decide_eq_false (by rw [not_lt]; linarith only [hp])).symm
  · simp only [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.cast_signedSignificand,
      ite_true] at h ⊢
    refine (decide_eq_true ?_).symm
    refine lt_of_le_of_ne ?_ h
    linarith only [hp]

/-- A positive value times a zero is that zero. -/
theorem pos_mul_zero {a z : Binary64} (ha : Fin64 a) (h0 : 0 < val a)
    (hz : z = zero64 ∨ z = nzero64) : a * z = z ∧ z * a = z := by
  obtain ⟨dx, hdx⟩ := Model.exists_toDyadic?_of_isFinite ha
  have hr : dx.toReal = val a := by
    show dx.toReal = Model.toReal (ExecFloat.Binary.toModel a)
    rw [Model.toReal_eq, hdx]
  have hn : dx.negative = false := by
    rw [dyadic_neg_iff dx (by rw [hr]; exact h0.ne'), hr]
    exact decide_eq_false (not_lt.2 h0.le)
  constructor <;> rcases hz with rfl | rfl
  all_goals
    rw [← ExecFloat.Binary.ofModel_toModel (_ * _), ExecFloat.Binary.toModel_hMul,
      Model.Proof.mul_eq_spec]
    unfold Model.Spec.mul
    rw [hdx, Model.toDyadic?_eq_zero_of_isZero_eq_true _
      (by decide : Model.isZero (ExecFloat.Binary.toModel (_ : Binary64)) = true)]
    simp only [hn, beq_self_eq_true, Bool.or_true, Bool.true_or, ite_true]
    decide

theorem rnd_zero : rndF zero64 = F32.zero32 ∧ rndF nzero64 = nzero32 := by decide
theorem ext_zero : extF F32.zero32 = zero64 ∧ extF nzero32 = nzero64 := by decide
theorem ext_inf : extF F32.inf32 = inf64 ∧ extF F32.ninf32 = ninf64 := by decide

/-! ## Infinities -/

/-- An infinity times a nonzero value: the infinity of the product's sign. -/
theorem inf_mul {b : Binary64} (hb : Fin64 b) (h0 : val b ≠ 0) :
    inf64 * b = F64.infOf64 (val b) ∧ ninf64 * b = F64.infOf64 (-val b) := by
  have hnb : Model.isNaN (ExecFloat.Binary.toModel b) = false := F64.not_nan_of_fin hb
  have hib : Model.isInfinite (ExecFloat.Binary.toModel b) = false :=
    Model.isInfinite_eq_false_of_isFinite_eq_true _ hb
  have hzb : Model.isZero (ExecFloat.Binary.toModel b) = false := by
    cases h : Model.isZero (ExecFloat.Binary.toModel b)
    · rfl
    · exact absurd (Model.toReal_eq_zero_of_isZero _ h) h0
  have hs : Model.signBit (ExecFloat.Binary.toModel b) = decide (val b < 0) := by
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [decide_eq_true h]; exact Model.signBit_eq_true_of_toReal_neg h
    · rw [decide_eq_false (not_lt.2 h.le)]; exact Model.signBit_eq_false_of_toReal_pos hb h
  have key : ∀ a : Binary64, Model.toDyadic? (ExecFloat.Binary.toModel a) = none →
      Model.isNaN (ExecFloat.Binary.toModel a) = false →
      Model.isInfinite (ExecFloat.Binary.toModel a) = true →
      a * b = (ExecFloat.Binary.ofModel (Model.nativeOverflow F64.fmt
        (Model.signBit (ExecFloat.Binary.toModel a) != decide (val b < 0))) : Binary64) := by
    intro a h1 h2 h3
    rw [← ExecFloat.Binary.ofModel_toModel (a * b), ExecFloat.Binary.toModel_hMul,
      Model.Proof.mul_eq_spec]
    unfold Model.Spec.mul
    rw [h1, (Model.chooseNaN2_eq_none_iff _ _).2 ⟨h2, hnb⟩]
    simp only [h3, hzb, ite_true, Bool.false_eq_true, ite_false]
    rw [hs]; rfl
  constructor
  · rw [key inf64 (by decide) (by decide) (by decide)]
    unfold F64.infOf64
    by_cases h : val b < 0
    · rw [decide_eq_true h, ite_eq_left h]; decide
    · rw [decide_eq_false h, ite_eq_right h]; decide
  · rw [key ninf64 (by decide) (by decide) (by decide)]
    unfold F64.infOf64
    by_cases h : val b < 0
    · rw [decide_eq_true h, ite_eq_right (by linarith only [h])]; decide
    · have h' : -val b < 0 := by
        have := lt_of_le_of_ne (not_lt.1 h) (Ne.symm h0)
        linarith only [this]
      rw [decide_eq_false h, ite_eq_left h']; decide

theorem rnd_infOf (r : ℝ) : rndF (F64.infOf64 r) = infOf32 r := by
  unfold F64.infOf64 infOf32
  by_cases h : r < 0
  · rw [ite_eq_left h, ite_eq_left h]; decide
  · rw [ite_eq_right h, ite_eq_right h]; decide

theorem infOf32_congr {r s : ℝ} (h : r < 0 ↔ s < 0) : infOf32 r = infOf32 s := by
  unfold infOf32; simp only [h]

theorem infOf64_congr {r s : ℝ} (h : r < 0 ↔ s < 0) : F64.infOf64 r = F64.infOf64 s := by
  unfold F64.infOf64; simp only [h]

theorem inf_sq : inf64 * inf64 = inf64 ∧ ninf64 * ninf64 = inf64 := by decide

theorem infOf64_pos {r : ℝ} (h : 0 < r) : F64.infOf64 r = inf64 := by
  unfold F64.infOf64; rw [ite_eq_right (not_lt.2 h.le)]; rfl

theorem infOf64_neg {r : ℝ} (h : r < 0) : F64.infOf64 r = ninf64 := by
  unfold F64.infOf64; rw [ite_eq_left h]; rfl

end Mathri.Complex
