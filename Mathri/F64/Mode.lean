/-
The binary64 operations of `Mathri.IR.Exp.evalM` in a rounding mode `m`: a finite result is the
rounding in `m` of the exact one (`Model.roundAt fmt z m`), within `2u·|z| + 2η` of it (one ulp,
twice the bound of round-to-nearest, `roundAtM_err`), and exact when the exact one is on the grid.
-/
import Mathri.F64.Cvt
import Mathri.IR.Mode

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `ext` in the mode `m` (exact: binary64 holds every binary32). -/
def extM (m : Mode) (a : Binary32) : Binary64 :=
  ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary32 FloatFormat.binary64
    (ExecFloat.Binary.toModel a) m)

/-- `rnd` in the mode `m`. -/
def rndM (m : Mode) (a : Binary64) : Binary32 :=
  ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary64 FloatFormat.binary32
    (ExecFloat.Binary.toModel a) m)

/-- Rounding in any mode at binary64 is within `2u·|z| + 2η` of `z`. -/
theorem roundAtM_err (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ 2 * u * |z| + 2 * η := by
  obtain ⟨δ, e, hr, hδ, he, -⟩ := Model.round_standardModel fmt (roundingFunction m) z
  rw [← Model.roundAt_eq_round] at hr
  rw [Model.unitRoundoffAt_eq, fmt_frac] at hδ
  rw [Model.underflowErrorAt_eq, fmt_minSub] at he
  rw [hr, show z * (1 + δ) + e - z = z * δ + e by ring]
  calc |z * δ + e| ≤ |z| * |δ| + |e| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |z| * (2 * u) + 2 * η := by
        gcongr
        · simpa [u] using hδ
        · simpa [η] using he
    _ = 2 * u * |z| + 2 * η := by ring

theorem abs_le_of_sub' {x y e : ℝ} (h : |x - y| ≤ e) : |x| ≤ |y| + e := by
  have := abs_sub_abs_le_abs_sub x y; linarith

/-- On the grid, rounding in any mode is exact. -/
theorem roundAtM_of_onGrid (m : Mode) {x : ℝ} (h : OnGrid x) : Model.roundAt fmt x m = x :=
  Model.roundAt_of_genericFormat fmt ((onGrid_iff x).2 h) m

section

variable (m : Mode) {a b c : Binary64}

theorem addM_spec (ha : Fin64 a) (hb : Fin64 b) (hr : |val a + val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      val (ExecFloat.Binary.add a b m) = Model.roundAt fmt (val a + val b) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_add]
  exact Model.add_finite_roundAt fmt_ieee ha hb (hr.trans big_le_posMax)

theorem subM_spec (ha : Fin64 a) (hb : Fin64 b) (hr : |val a - val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧
      val (ExecFloat.Binary.sub a b m) = Model.roundAt fmt (val a - val b) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_sub]
  exact Model.sub_finite_roundAt fmt_ieee ha hb (hr.trans big_le_posMax)

theorem mulM_spec (ha : Fin64 a) (hb : Fin64 b) (hr : |val a * val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      val (ExecFloat.Binary.mul a b m) = Model.roundAt fmt (val a * val b) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_mul]
  exact Model.mul_finite_roundAt fmt_ieee ha hb (hr.trans big_le_posMax)

theorem fmaM_spec (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

theorem addM_err (ha : Fin64 a) (hb : Fin64 b) (hr : |val a + val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ 2 * u * |val a + val b| + 2 * η := by
  obtain ⟨f, v⟩ := addM_spec m ha hb hr
  exact ⟨f, by rw [v]; exact roundAtM_err m _⟩

theorem subM_err (ha : Fin64 a) (hb : Fin64 b) (hr : |val a - val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧
      |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ 2 * u * |val a - val b| + 2 * η := by
  obtain ⟨f, v⟩ := subM_spec m ha hb hr
  exact ⟨f, by rw [v]; exact roundAtM_err m _⟩

theorem mulM_err (ha : Fin64 a) (hb : Fin64 b) (hr : |val a * val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ 2 * u * |val a * val b| + 2 * η := by
  obtain ⟨f, v⟩ := mulM_spec m ha hb hr
  exact ⟨f, by rw [v]; exact roundAtM_err m _⟩

theorem mulM_exact (ha : Fin64 a) (hb : Fin64 b) (hr : |val a * val b| ≤ 2 ^ (1023 : ℤ))
    (hg : OnGrid (val a * val b)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧ val (ExecFloat.Binary.mul a b m) = val a * val b := by
  obtain ⟨f, v⟩ := mulM_spec m ha hb hr
  exact ⟨f, by rw [v]; exact roundAtM_of_onGrid m hg⟩

theorem subM_exact (ha : Fin64 a) (hb : Fin64 b) (hr : |val a - val b| ≤ 2 ^ (1023 : ℤ))
    (hg : OnGrid (val a - val b)) :
    Fin64 (ExecFloat.Binary.sub a b m) ∧ val (ExecFloat.Binary.sub a b m) = val a - val b := by
  obtain ⟨f, v⟩ := subM_spec m ha hb hr
  exact ⟨f, by rw [v]; exact roundAtM_of_onGrid m hg⟩

/-- One multiplication in the mode `m`: finite, within `2u·|z| + 2η`, and at most `2|z| + 1`. -/
theorem rm_mul {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hAB : A * B ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ 2 * u * |val a * val b| + 2 * η ∧
      |val (ExecFloat.Binary.mul a b m)| ≤ 2 * (A * B) + 1 := by
  have hp : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)
  have h64 : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hf, he⟩ := mulM_err m ha hb (hp.trans (hAB.trans h64))
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub' he
  have h1 : 2 * u * |val a * val b| ≤ A * B := by
    have : 2 * u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a * val b)]
  have h2 : 2 * η ≤ 1 := by norm_num
  linarith

/-- One addition in the mode `m`: finite, within `2u·|z| + 2η`, and at most `2|z| + 1`. -/
theorem rm_add {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A) (hB : |val b| ≤ B)
    (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ 2 * u * |val a + val b| + 2 * η ∧
      |val (ExecFloat.Binary.add a b m)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add hA hB)
  have h64 : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨hf, he⟩ := addM_err m ha hb (hp.trans (hAB.trans h64))
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub' he
  have h1 : 2 * u * |val a + val b| ≤ A + B := by
    have : 2 * u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a + val b)]
  have h2 : 2 * η ≤ 1 := by norm_num
  linarith

end

/-- Between two grid points, a rounding in any mode stays between them. -/
theorem roundAtM_between (m : Mode) {g0 g1 z : ℝ} (hg0 : OnGrid g0) (hg1 : OnGrid g1)
    (h0 : g0 ≤ z) (h1 : z ≤ g1) :
    g0 ≤ Model.roundAt fmt z m ∧ Model.roundAt fmt z m ≤ g1 := by
  constructor
  · calc g0 = Model.roundAt fmt g0 m := (roundAtM_of_onGrid m hg0).symm
      _ ≤ Model.roundAt fmt z m := Model.roundAt_mono fmt h0 m
  · calc Model.roundAt fmt z m ≤ Model.roundAt fmt g1 m := Model.roundAt_mono fmt h1 m
      _ = g1 := roundAtM_of_onGrid m hg1

/-- `ext` is exact in any mode. -/
theorem extM_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) :
    Fin64 (extM m a) ∧ val (extM m a) = F32.val a := by
  obtain ⟨hf, hv⟩ := ext_spec ha
  have hg : OnGrid (F32.val a) := hv ▸ onGrid_val hf
  have hb : |(ExecFloat.Binary.toModel a).toReal| ≤ (Model.posMaxFinite fmt).toReal := by
    have := F32.posMax_eq
    simp only [F32.fmt] at this
    refine (Model.abs_toReal_le_posMaxFinite_of_isFinite _ ha).trans (le_trans (le_of_eq this) ?_)
    rw [posMax_eq]; norm_num
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt fmt_ieee m ha hb
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold extM val
  exact (ExecFloat.Binary.toReal_ofModel _).trans (h2.trans (roundAtM_of_onGrid m hg))

/-- `rnd` in any mode is the binary32 rounding in that mode, up to the largest finite binary32. -/
theorem rndM_spec (m : Mode) {a : Binary64} (ha : Fin64 a)
    (hr : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal) :
    F32.Fin32 (rndM m a) ∧ F32.val (rndM m a) = Model.roundAt F32.fmt (val a) m := by
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha hr
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndM F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

end Mathri.F64
