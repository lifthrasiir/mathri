/-
Binary64 operations up to the largest finite value: a product of finite operands no larger than
it is finite (`mul_fin_max`), and a nonnegative sum is either finite and `RN(a + b)`, or `+∞`,
and then the exact sum is beyond it (`add_ovf`); likewise a positive product (`mul_ovf`).
-/
module

public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- The sum of finite operands is one rounding of an exact dyadic. -/
theorem add_dyadic {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    ∃ d : FloatLib.Numerics.Dyadic, ExecFloat.Binary.toModel (a + b) = Model.roundDyadic fmt d ∧
      d.toReal = val a + val b := by
  obtain ⟨dx, hdx⟩ := Model.exists_toDyadic?_of_isFinite ha
  obtain ⟨dy, hdy⟩ := Model.exists_toDyadic?_of_isFinite hb
  refine ⟨Model.addDyadic dx dy, ?_, ?_⟩
  · rw [ExecFloat.Binary.toModel_hAdd]
    simp [Model.Proof.add_eq_spec, Model.Spec.add, hdx, hdy]
    rfl
  · rw [Model.Dyadic.toReal_addDyadic]
    simp [val, ExecFloat.Binary.toReal, Model.toReal_eq, hdx, hdy]

/-- A finite value is no larger than the largest finite value. -/
theorem abs_val_le_max {a : Binary64} (ha : Fin64 a) :
    |val a| ≤ (Model.posMaxFinite fmt).toReal :=
  Model.abs_toReal_le_posMaxFinite_of_isFinite _ ha

/-- A product no larger than the largest finite value is finite. -/
theorem mul_fin_max {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (hr : |val a * val b| ≤ (Model.posMaxFinite fmt).toReal) : Fin64 (a * b) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hMul]
  refine Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ fmt_ieee ha hb ?_
  rw [← abs_mul]; exact hr

/-- Rounding keeps a real nonnegative. -/
theorem roundAt_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ Model.roundAt fmt v := by
  have := Model.roundAt_mono fmt h
  rwa [show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero] at this

/-- The largest finite value is on the grid. -/
private theorem roundAt_posMax : Model.roundAt fmt (Model.posMaxFinite fmt).toReal =
    (Model.posMaxFinite fmt).toReal := by
  rw [posMax_eq]
  have := roundAt_int_mul 9007199254740991 971 (by norm_num) (by norm_num)
  push_cast at this
  exact this

private theorem dyadic_neg_false (d : FloatLib.Numerics.Dyadic) (h : 0 < d.toReal) :
    d.negative = false := by
  rcases d with ⟨s, m, e⟩
  cases s
  · rfl
  · exfalso
    simp only [Dyadic.toReal, Dyadic.cast_signedSignificand, ite_true] at h
    have : (0 : ℝ) ≤ (m : ℝ) * 2 ^ e := mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
    linarith

set_option maxRecDepth 8000 in
/-- **Addition up to overflow.** -/
theorem add_ovf {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : 0 ≤ val a + val b) :
    (Fin64 (a + b) ∧ val (a + b) = Model.roundAt fmt (val a + val b)) ∨
      (a + b = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
        (Model.posMaxFinite fmt).toReal < val a + val b) := by
  obtain ⟨d, hd, hdv⟩ := add_dyadic ha hb
  by_cases hle : |Model.roundAt fmt d.toReal| ≤ (Model.posMaxFinite fmt).toReal
  · obtain ⟨h1, -⟩ := (Model.roundDyadic_spec fmt d).1 hle
    have hf : Fin64 (a + b) := by
      unfold Fin64 ExecFloat.Binary.isFinite; rw [hd]; exact h1
    exact .inl ⟨hf, add_val hf⟩
  · right
    have hgt : (Model.posMaxFinite fmt).toReal < val a + val b := by
      by_contra hc
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [roundAt_posMax] at this
      exact hle (by rw [hdv, abs_of_nonneg (roundAt_nonneg h0)]; exact this)
    refine ⟨?_, hgt⟩
    have hpos : 0 < d.toReal := by
      rw [hdv]; exact lt_of_le_of_lt (by rw [posMax_eq]; positivity) hgt
    have ho := (Model.roundDyadic_spec fmt d).2 (lt_of_not_ge hle)
    rw [dyadic_neg_false d hpos] at ho
    rw [← ExecFloat.Binary.ofModel_toModel (a + b), hd, ho]
    decide

/-- A nonzero product of finite operands is one rounding of an exact dyadic. -/
private theorem mul_dyadic {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : val a * val b ≠ 0) :
    ∃ d : FloatLib.Numerics.Dyadic, ExecFloat.Binary.toModel (a * b) = Model.roundDyadic fmt d ∧
      d.toReal = val a * val b := by
  obtain ⟨dx, hdx⟩ := Model.exists_toDyadic?_of_isFinite ha
  obtain ⟨dy, hdy⟩ := Model.exists_toDyadic?_of_isFinite hb
  have hv := Model.toReal_mulDyadic_of_toDyadic?_some hdx hdy
  have hva : Model.toReal (ExecFloat.Binary.toModel a) * Model.toReal (ExecFloat.Binary.toModel b) =
      val a * val b := rfl
  rw [hva] at hv
  have hs : (dx.significand == 0 || dy.significand == 0) = false := by
    by_contra hc
    simp only [Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at hc
    apply h0
    rw [← hv]
    rcases hc with hc | hc <;> simp [Dyadic.toReal, hc]
  refine ⟨_, ?_, hv⟩
  rw [ExecFloat.Binary.toModel_hMul, Model.Proof.mul_eq_spec]
  simp only [Model.Spec.mul, hdx, hdy, hs, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option maxRecDepth 8000 in
/-- **Multiplication up to overflow**, for a positive product. -/
theorem mul_ovf {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : 0 < val a * val b) :
    (Fin64 (a * b) ∧ val (a * b) = Model.roundAt fmt (val a * val b)) ∨
      (a * b = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
        (Model.posMaxFinite fmt).toReal < val a * val b) := by
  obtain ⟨d, hd, hdv⟩ := mul_dyadic ha hb h0.ne'
  by_cases hle : |Model.roundAt fmt d.toReal| ≤ (Model.posMaxFinite fmt).toReal
  · obtain ⟨h1, -⟩ := (Model.roundDyadic_spec fmt d).1 hle
    have hf : Fin64 (a * b) := by
      unfold Fin64 ExecFloat.Binary.isFinite; rw [hd]; exact h1
    exact .inl ⟨hf, mul_val hf⟩
  · right
    have hgt : (Model.posMaxFinite fmt).toReal < val a * val b := by
      by_contra hc
      have := Model.roundAt_mono fmt (not_lt.1 hc)
      rw [roundAt_posMax] at this
      exact hle (by rw [hdv, abs_of_nonneg (roundAt_nonneg h0.le)]; exact this)
    refine ⟨?_, hgt⟩
    have hpos : 0 < d.toReal := by rw [hdv]; exact h0
    have ho := (Model.roundDyadic_spec fmt d).2 (lt_of_not_ge hle)
    rw [dyadic_neg_false d hpos] at ho
    rw [← ExecFloat.Binary.ofModel_toModel (a * b), hd, ho]
    decide

end Mathri.F64
