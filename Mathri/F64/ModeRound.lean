/-
`rnd` in any mode as the rounding of a positive real (`Mathri.F32.IsRound`): a positive binary64
up to the largest finite binary32 that rounds like `v` gives the rounding of `v`, a zero result
included, whose sign bit is clear.
-/
module

public import Mathri.F64.Mode
public import Mathri.F32.Directed
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.IR (Mode)

private theorem sign_magDown (mant : ℕ) (e : ℤ) :
    Model.signBit (Model.roundDyadicMagnitudeDown F32.fmt false mant e) = false := by
  unfold Model.roundDyadicMagnitudeDown
  dsimp only
  split_ifs <;> simp

private theorem sign_magUp (mant : ℕ) (e : ℤ) :
    Model.signBit (Model.roundDyadicMagnitudeUp F32.fmt false mant e) = false := by
  have ho : Model.signBit (Model.nativeOverflow F32.fmt false) = false := by decide
  unfold Model.roundDyadicMagnitudeUp Model.packRoundedSubnormal Model.packRoundedNormal
  dsimp only
  split_ifs <;> simp

/-- Directed rounding of a nonnegative dyadic has a clear sign bit. -/
private theorem sign_round (m : Mode) (d : FloatLib.Numerics.Dyadic) (hd : d.negative = false) :
    Model.signBit (Model.Internal.Directed.roundDyadic F32.fmt m d) = false := by
  have hn : Model.signBit (Model.roundDyadic F32.fmt d) = false :=
    (Model.signBit_roundDyadic (by decide) d).trans hd
  have ha : Model.signBit (Model.roundDyadicAway F32.fmt d) = false := by
    unfold Model.roundDyadicAway; rw [hd]
    split_ifs <;> simp only [sign_magUp, Model.signBit_zero, Bool.false_and]
  cases m <;> simp only [Model.Internal.Directed.roundDyadic]
  · exact hn
  · unfold Model.roundDyadicNearestAway; split_ifs
    · exact ha
    · exact hn
  · unfold Model.roundDyadicTowardZero; rw [hd]
    split_ifs <;> simp only [sign_magDown, Model.signBit_zero, Bool.false_and]
  · unfold Model.roundDyadicUp; rw [hd]; simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> simp only [sign_magUp, Model.signBit_zero, Bool.false_and]
  · unfold Model.roundDyadicDown; rw [hd]; simp only [Bool.false_eq_true, ite_false]
    split_ifs <;> simp only [sign_magDown, Model.signBit_zero, Bool.false_and]
  · exact ha

/-- `rnd` of a positive binary64 has a clear sign bit, in every mode. -/
theorem signBit_rndM (m : Mode) {a : Binary64} (ha : Fin64 a) (hpos : 0 < val a) :
    F32.signBit (rndM m a) = false := by
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite ha
  have hdv : d.toReal = val a := by
    show d.toReal = Model.toReal (ExecFloat.Binary.toModel a)
    rw [Model.toReal_eq, hd]
  have hneg : d.negative = false := by
    by_contra h
    have h' : d.negative = true := by simpa using h
    have : d.toReal ≤ 0 := by
      simp only [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.cast_signedSignificand, h',
        ite_true]
      have : (0 : ℝ) ≤ (d.significand : ℝ) * 2 ^ d.exponent := by positivity
      linarith
    linarith
  have hc : Model.cast FloatFormat.binary64 FloatFormat.binary32 (ExecFloat.Binary.toModel a) m =
      Model.Internal.Directed.roundDyadic F32.fmt m d :=
    KernelPath.cast_of_finite m _ d hd (by decide)
  have hM : ExecFloat.Binary.toModel (rndM m a) =
      Model.cast FloatFormat.binary64 FloatFormat.binary32 (ExecFloat.Binary.toModel a) m :=
    ExecFloat.Binary.toModel_ofModel _
  have hsb : Model.signBit (ExecFloat.Binary.toModel (rndM m a)) = false := by
    rw [hM, hc]; exact sign_round m d hneg
  obtain ⟨hs, -, -⟩ := F32.fields_of_word (ExecFloat.Binary.toModel (rndM m a))
  have hb : ExecFloat.Binary.toNatBits (rndM m a) =
      (ExecFloat.Binary.toModel (rndM m a)).bits.toNat := rfl
  have hlt := F32.bits32_lt (rndM m a)
  have h1 : ¬ ((ExecFloat.Binary.toModel (rndM m a)).bits.toNat / 2 ^ 31 = 1) := by
    have := hs.symm.trans hsb
    simp only [decide_eq_false_iff_not] at this
    exact this
  unfold F32.signBit
  rw [hb] at hlt ⊢
  simp only [decide_eq_false_iff_not, not_le]
  omega

/-- **`rnd` gives the rounding of `v`** in every mode, from a positive binary64 up to the largest
finite binary32 that rounds like the positive `v`. -/
theorem rndM_isRound (m : Mode) {a : Binary64} (ha : Fin64 a) (hpos : 0 < val a)
    (hmax : val a ≤ F32.maxR) {v : ℝ} (hv : 0 < v)
    (heq : Model.roundAt F32.fmt (val a) m = Model.roundAt F32.fmt v m) :
    F32.IsRound m v (rndM m a) := by
  have hr : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [abs_of_pos hpos]; exact hmax
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha hr
  have hf : F32.Fin32 (rndM m a) :=
    (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1
  have hval : F32.val (rndM m a) = Model.roundAt F32.fmt v m := by
    unfold rndM F32.val
    exact ((ExecFloat.Binary.toReal_ofModel _).trans h2).trans heq
  have hb : |Model.roundAt F32.fmt v m| ≤ F32.maxR := hval ▸ F32.abs_val_le_max hf
  unfold F32.IsRound
  simp only [hb, ite_true]
  refine ⟨hf, hval, fun _ => ?_⟩
  rw [signBit_rndM m ha hpos]
  simp only [Bool.false_eq_true, false_iff, not_lt]
  exact hv.le

end Mathri.F64
