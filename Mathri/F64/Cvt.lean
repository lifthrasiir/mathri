/-
The conversions of MathriIR that involve binary64: `ext` (binary32 to binary64, exact), `rnd`
(binary64 to binary32, nearest-even) and `cvt64` (a signed 64-bit integer to binary64).
-/
import Mathri.F64.Ops
import Mathri.F32.Cvt

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open FloatLib.Numerics.Representations

/-- The meaning of `ext`. -/
def extF (a : Binary32) : Binary64 :=
  ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary32 FloatFormat.binary64
    (ExecFloat.Binary.toModel a))

/-- The meaning of `rnd`. -/
def rndF (a : Binary64) : Binary32 :=
  ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary64 FloatFormat.binary32
    (ExecFloat.Binary.toModel a))

/-- The meaning of `cvt64`. -/
def cvt64F (a : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofModel (ExecDType.convertFromInt FloatFormat.binary64 (⟨a⟩ : FixedInt 64) .nearest)

/-- A finite binary32 value cast to binary64: the nearest rounding of its dyadic value. -/
private theorem ext_eq (x : Model FloatFormat.binary32) (hx : x.isFinite = true) :
    ∃ d : FloatLib.Numerics.Dyadic, d.toReal = x.toReal ∧
      Model.cast FloatFormat.binary32 FloatFormat.binary64 x = Model.roundDyadic FloatFormat.binary64 d := by
  have hnan := Model.isNaN_eq_false_of_isFinite_eq_true x hx
  have hinf := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hx
  refine ⟨d, by rw [Model.toReal_eq, hd], ?_⟩
  simp only [Model.cast, Model.Internal.Nearest.cast, hnan, hinf, Bool.false_eq_true, dite_false]
  rw [dite_eq_right_of_eq_false (by decide), dite_eq_right_of_eq_false (by decide)]
  simp [hd]

private theorem rnd_eq (x : Model FloatFormat.binary64) (hx : x.isFinite = true) :
    ∃ d : FloatLib.Numerics.Dyadic, d.toReal = x.toReal ∧
      Model.cast FloatFormat.binary64 FloatFormat.binary32 x = Model.roundDyadic FloatFormat.binary32 d := by
  have hnan := Model.isNaN_eq_false_of_isFinite_eq_true x hx
  have hinf := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hx
  refine ⟨d, by rw [Model.toReal_eq, hd], ?_⟩
  simp only [Model.cast, Model.Internal.Nearest.cast, hnan, hinf, Bool.false_eq_true, dite_false]
  rw [dite_eq_right_of_eq_false (by decide), dite_eq_right_of_eq_false (by decide)]
  simp [hd]

private theorem ext_model (x : Model FloatFormat.binary32) (hx : x.isFinite = true) :
    (Model.cast FloatFormat.binary32 FloatFormat.binary64 x).isFinite = true ∧
      (Model.cast FloatFormat.binary32 FloatFormat.binary64 x).toReal = x.toReal := by
  obtain ⟨d, hd, hc⟩ := ext_eq x hx
  have hfin : (Model.cast FloatFormat.binary32 FloatFormat.binary64 x).isFinite = true := by
    rw [hc]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ fmt_ieee
    rw [hd]
    refine (Model.abs_toReal_le_posMaxFinite_of_isFinite _ hx).trans ?_
    have := F32.posMax_eq
    simp only [F32.fmt] at this
    rw [this]
    refine le_trans ?_ (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (128 : ℤ) ≤ 1023))
      big_le_posMax)
    norm_num
  exact ⟨hfin, Model.cast_exact_of_gridExtension _ fmt_ieee (by decide) (by decide) hfin⟩

private theorem rnd_model (x : Model FloatFormat.binary64) (hx : x.isFinite = true)
    (hr : |x.toReal| ≤ 2 ^ (127 : ℤ)) :
    (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).isFinite = true ∧
      (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).toReal =
        Model.roundAt FloatFormat.binary32 x.toReal := by
  obtain ⟨d, hd, hc⟩ := rnd_eq x hx
  have hfin : (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).isFinite = true := by
    rw [hc]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ F32.fmt_ieee
    rw [hd]
    exact hr.trans F32.big_le_posMax
  exact ⟨hfin, Model.cast_eq_roundAt F32.fmt_ieee _ hfin⟩

/-- `ext` is exact. -/
theorem ext_spec {a : Binary32} (ha : F32.Fin32 a) : Fin64 (extF a) ∧ val (extF a) = F32.val a := by
  obtain ⟨h1, h2⟩ := ext_model (ExecFloat.Binary.toModel a) ha
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold extF val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

private theorem rnd_model_max (x : Model FloatFormat.binary64) (hx : x.isFinite = true)
    (hr : |x.toReal| ≤ (Model.posMaxFinite F32.fmt).toReal) :
    (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).isFinite = true ∧
      (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).toReal =
        Model.roundAt FloatFormat.binary32 x.toReal := by
  obtain ⟨d, hd, hc⟩ := rnd_eq x hx
  have hfin : (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).isFinite = true := by
    rw [hc]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ F32.fmt_ieee
    rw [hd]
    exact hr
  exact ⟨hfin, Model.cast_eq_roundAt F32.fmt_ieee _ hfin⟩

/-- `rnd` is the nearest-even binary32 rounding up to the largest finite binary32 value. -/
theorem rnd_spec_max {a : Binary64} (ha : Fin64 a)
    (hr : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal) :
    F32.Fin32 (rndF a) ∧ F32.val (rndF a) = Model.roundAt F32.fmt (val a) := by
  obtain ⟨h1, h2⟩ := rnd_model_max (ExecFloat.Binary.toModel a) ha hr
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndF F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- `rnd` is the nearest-even binary32 rounding, when the value is within binary32 range. -/
theorem rnd_spec {a : Binary64} (ha : Fin64 a) (hr : |val a| ≤ 2 ^ (127 : ℤ)) :
    F32.Fin32 (rndF a) ∧ F32.val (rndF a) = Model.roundAt F32.fmt (val a) := by
  obtain ⟨h1, h2⟩ := rnd_model (ExecFloat.Binary.toModel a) ha hr
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndF F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- `cvt64` is finite and the nearest-even rounding of the signed integer. -/
theorem cvt64_spec (a : BitVec 64) :
    Fin64 (cvt64F a) ∧ val (cvt64F a) = Model.roundAt fmt (a.toInt : ℝ) := by
  have hfin : Model.isFinite (ExecDType.convertFromInt FloatFormat.binary64
      (⟨a⟩ : FixedInt 64) .nearest) = true := by
    let n := FixedInt.toInt (⟨a⟩ : FixedInt 64)
    simp only [ExecDType.convertFromInt]
    simp only [ExecDType.Internal.Status.convertFromInt]
    change Model.isFinite
      (Model.Internal.Directed.roundDyadic FloatFormat.binary64 .nearest
        ({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
          FloatLib.Numerics.Dyadic)) = true
    simp only [Model.Internal.Directed.roundDyadic]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ fmt_ieee
    have hn : |(n : ℝ)| ≤ 2 ^ 63 := by
      have h1 := BitVec.toInt_lt (x := a)
      have h2 := BitVec.le_toInt (x := a)
      have : |n| ≤ 2 ^ 63 := by
        change |a.toInt| ≤ _; rw [abs_le]; constructor <;> push_cast at h1 h2 <;> omega
      rw [← Int.cast_abs]; exact_mod_cast this
    have hd : (({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
        FloatLib.Numerics.Dyadic)).toReal = n := by
      cases n <;> simp [FloatLib.Numerics.Dyadic.toReal]
    rw [hd]
    refine hn.trans (le_trans ?_ (le_trans (zpow_le_zpow_right₀ (by norm_num)
      (by norm_num : (63 : ℤ) ≤ 1023)) big_le_posMax))
    norm_num
  refine ⟨?_, ?_⟩
  · unfold cvt64F Fin64
    exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans hfin
  · unfold cvt64F val
    exact (ExecFloat.Binary.toReal_ofModel _).trans
      (ExecDType.convertFromInt_nearest_eq_round _ fmt_ieee hfin)

end Mathri.F64
