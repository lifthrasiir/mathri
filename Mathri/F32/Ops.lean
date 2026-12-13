/-
The binary32 operations of MathriIR, one lemma each: when the result is finite, how far it is from
the exact real result, and when it is exact.

`u = 2^-24` is the unit roundoff and `η = 2^-150` half the subnormal spacing; every nearest-even
rounding is within `u·|z| + η` of its exact value `z`.
-/
module

public import Mathri.F32.Bits

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- Unit roundoff. -/
noncomputable abbrev u : ℝ := 2 ^ (-24 : ℤ)
/-- Half the subnormal spacing: the absolute part of a rounding error. -/
noncomputable abbrev η : ℝ := 2 ^ (-150 : ℤ)

/-- Whether a binary32 value is finite. -/
abbrev Fin32 (x : Binary32) : Prop := ExecFloat.Binary.isFinite x = true

theorem posMax_eq : (Model.posMaxFinite fmt).toReal = 16777215 * 2 ^ (104 : ℤ) :=
  Model.toReal_posMaxFinite_of_eq fmt (by decide) (by decide)

/-- A comfortable bound below the largest finite value. -/
theorem big_le_posMax : (2 : ℝ) ^ (127 : ℤ) ≤ (Model.posMaxFinite fmt).toReal := by
  rw [posMax_eq, show (127 : ℤ) = 23 + 104 by norm_num, zpow_add₀ (by norm_num)]
  have : (0 : ℝ) < 2 ^ (104 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (104 : ℤ) = c at this ⊢
  norm_num
  nlinarith

theorem two_127 : (2 : ℝ) ^ (127 : ℤ) = 170141183460469231731687303715884105728 := by norm_num
theorem u_eq : u = 1 / 16777216 := by norm_num
theorem η_eq : η = 1 / 1427247692705959881058285969449495136382746624 := by norm_num

/-- `linarith` and `nlinarith` after turning `u` and `η` into atoms: on the `zpow` constants
themselves their preprocessing loses facts. -/
macro "lin" : tactic => `(tactic| (generalize u = U at *; generalize η = E at *; linarith))
macro "nlin" : tactic => `(tactic| (generalize u = U at *; generalize η = E at *; nlinarith))

theorem halfUlp_le (z : ℝ) : Model.halfUlpAt fmt z ≤ u * |z| + η := by
  have h := Model.halfUlpAt_le fmt z
  rwa [Model.unitRoundoffAt_eq, Model.underflowErrorAt_eq, fmt_frac, fmt_minSub] at h

section

variable {a b c : Binary32}

theorem fma_fin (ha : Fin32 a) (hb : Fin32 b) (hc : Fin32 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (127 : ℤ)) : Fin32 (ExecFloat.Binary.fma a b c) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.isFinite_fma_of_abs_toReal_fma_le_posMaxFinite _ _ _ fmt_ieee ha hb hc
    (hr.trans big_le_posMax)

theorem fma_err (h : Fin32 (ExecFloat.Binary.fma a b c)) :
    |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
      u * |val a * val b + val c| + η :=
  (ExecFloat.Binary.abs_toReal_fma_sub_le h).trans (halfUlp_le _)

theorem fma_exact (h : Fin32 (ExecFloat.Binary.fma a b c)) (hg : OnGrid (val a * val b + val c)) :
    val (ExecFloat.Binary.fma a b c) = val a * val b + val c := by
  rw [val, ExecFloat.Binary.toReal_fma_eq_roundAt h]
  exact roundAt_of_onGrid hg

theorem mul_fin (ha : Fin32 a) (hb : Fin32 b) (hr : |val a * val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (a * b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hMul]
  refine Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ fmt_ieee ha hb ?_
  rw [← abs_mul]; exact hr.trans big_le_posMax

theorem mul_err (h : Fin32 (a * b)) : |val (a * b) - val a * val b| ≤ u * |val a * val b| + η :=
  (ExecFloat.Binary.abs_toReal_mul_sub_le h).trans (halfUlp_le _)

theorem sub_fin (ha : Fin32 a) (hb : Fin32 b) (hr : |val a - val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (a - b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hSub]
  exact Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite _ _ fmt_ieee ha hb
    (hr.trans big_le_posMax)

theorem add_fin (ha : Fin32 a) (hb : Fin32 b) (hr : |val a + val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (a + b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite _ _ fmt_ieee ha hb
    (hr.trans big_le_posMax)

theorem add_val (h : Fin32 (a + b)) : val (a + b) = Model.roundAt fmt (val a + val b) := by
  rw [val, ExecFloat.Binary.toReal_add_eq_roundAt h]; rfl

theorem sub_exact (h : Fin32 (a - b)) (hg : OnGrid (val a - val b)) :
    val (a - b) = val a - val b := by
  rw [val, ExecFloat.Binary.toReal_sub_eq_roundAt h]
  exact roundAt_of_onGrid hg

theorem sub_val (h : Fin32 (a - b)) : val (a - b) = Model.roundAt fmt (val a - val b) := by
  rw [val, ExecFloat.Binary.toReal_sub_eq_roundAt h]; rfl

theorem fma_val (h : Fin32 (ExecFloat.Binary.fma a b c)) :
    val (ExecFloat.Binary.fma a b c) = Model.roundAt fmt (val a * val b + val c) := by
  rw [val, ExecFloat.Binary.toReal_fma_eq_roundAt h]; rfl

theorem mul_val (h : Fin32 (a * b)) : val (a * b) = Model.roundAt fmt (val a * val b) := by
  have h' : (Model.mul (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hMul] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hMul]
  exact Model.toReal_mul_eq_roundAt _ _ fmt_ieee h'

theorem neg_fin (ha : Fin32 a) : Fin32 (-a) := by
  unfold Fin32; rw [ExecFloat.Binary.isFinite_neg]; exact ha

theorem val_neg (ha : Fin32 a) : val (-a) = -val a := by
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_neg]
  exact Model.toReal_neg _ ha

theorem abs_fin (ha : Fin32 a) : Fin32 (ExecFloat.Binary.abs a) :=
  ExecFloat.Binary.isFinite_abs_of_isFinite ha

theorem val_abs (ha : Fin32 a) : val (ExecFloat.Binary.abs a) = |val a| := by
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_abs]
  exact Model.toReal_abs_of_isFinite _ (by decide) ha

theorem lt_iff (ha : Fin32 a) (hb : Fin32 b) : a < b ↔ val a < val b :=
  ExecFloat.Binary.lt_iff_toReal_lt ha hb

/-- The square root of a finite `a ≥ 0` (`+0`, `-0` included) is finite. -/
theorem sqrt_fin (ha : Fin32 a) (h0 : 0 ≤ val a) : Fin32 (ExecFloat.Binary.sqrt a) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_sqrt]
  exact Model.isFinite_sqrt_of_isFinite _ fmt_ieee ha
    (Model.isZero_or_signBit_eq_false_of_toReal_nonneg _ ha h0)

/-- The square root of a finite `a ≥ 0`, rounded once. -/
theorem sqrt_val (ha : Fin32 a) (h0 : 0 ≤ val a) :
    val (ExecFloat.Binary.sqrt a) = Model.roundAt fmt (Real.sqrt (val a)) := by
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_sqrt]
  exact Model.toReal_sqrt_eq_roundAt _ fmt_ieee ha
    (Model.isZero_or_signBit_eq_false_of_toReal_nonneg _ ha h0)

end

end Mathri.F32
