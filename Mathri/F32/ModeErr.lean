/-
One binary32 operation in any rounding mode `m`, for operands whose exact result is at most `4096`: finite,
the rounding of the exact result in `m`, and so within `2^-23·|z| + 2^-149` of it, twice the error of
round-to-nearest (`fmaM_step`, `addM_step`, `subM_step`, `mulM_step`), and exact on the grid
(`roundM_onGrid`); `addM_big`, `subM_big` and `mulM_big` go up to `2^127`.
-/
module

public import Mathri.F32.Ops
public import Mathri.IR.Mode
import Mathri.F32.Grid
import Mathri.F32.EFT
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded

@[expose] public section

namespace Mathri.F32

open Mathri.IR (Mode)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- A rounding in any mode, with the error of round-to-nearest doubled. -/
private theorem roundM_err (m : Mode) (z : ℝ) :
    |Model.roundAt fmt z m - z| ≤ 2 / 2 ^ 24 * |z| + 2 * (1 / 2 ^ 150) := by
  obtain ⟨δ, e, hr, hδ, he, -⟩ := Model.round_standardModel fmt (roundingFunction m) z
  rw [← Model.roundAt_eq_round] at hr
  rw [Model.unitRoundoffAt_eq, fmt_frac] at hδ
  rw [Model.underflowErrorAt_eq, fmt_minSub] at he
  have e1 : (2 : ℝ) * 2 ^ (-(((23 : ℕ) : ℤ) + 1)) = 2 / 2 ^ 24 := by norm_num
  have e2 : (2 : ℝ) * 2 ^ ((-149 : ℤ) - 1) = 2 * (1 / 2 ^ 150) := by norm_num
  rw [e1] at hδ; rw [e2] at he
  rw [hr, show z * (1 + δ) + e - z = z * δ + e by ring]
  have h1 := abs_add_le (z * δ) e
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hδ (abs_nonneg z)
  linarith only [h1, h2, he]

/-- Every mode keeps the grid. -/
theorem roundM_onGrid (m : Mode) {x : ℝ} (h : OnGrid x) : Model.roundAt fmt x m = x :=
  Model.roundAt_of_genericFormat fmt ((onGrid_iff x).2 h) m

private theorem bigM' {v : ℝ} (h : |v| ≤ 2 ^ (127 : ℤ)) : |v| ≤ (Model.posMaxFinite fmt).toReal :=
  h.trans (by rw [posMax_eq]; norm_num)

private theorem bigM {v : ℝ} (h : |v| ≤ 4096) : |v| ≤ (Model.posMaxFinite fmt).toReal :=
  h.trans (by rw [posMax_eq]; norm_num)

section
variable (m : Mode) {a b c : Binary32}

theorem fmaM_step (ha : Fin32 a) (hb : Fin32 b) (hc : Fin32 c) (hr : |val a * val b + val c| ≤ 4096) :
    Fin32 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        2 / 2 ^ 24 * |val a * val b + val c| + 2 * (1 / 2 ^ 150) ∧
      (OnGrid (val a * val b + val c) → val (ExecFloat.Binary.fma a b c m) = val a * val b + val c) := by
  have h : Fin32 (ExecFloat.Binary.fma a b c m) ∧ val (ExecFloat.Binary.fma a b c m) =
      Model.roundAt fmt (val a * val b + val c) m := by
    unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_fma]
    exact Model.fma_finite_roundAt fmt_ieee ha hb hc (bigM hr)
  exact ⟨h.1, h.2 ▸ roundM_err m _, fun g => h.2.trans (roundM_onGrid m g)⟩

theorem addM_step (ha : Fin32 a) (hb : Fin32 b) (hr : |val a + val b| ≤ 4096) :
    Fin32 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ 2 / 2 ^ 24 * |val a + val b| + 2 * (1 / 2 ^ 150) ∧
      (OnGrid (val a + val b) → val (ExecFloat.Binary.add a b m) = val a + val b) := by
  have h : Fin32 (ExecFloat.Binary.add a b m) ∧ val (ExecFloat.Binary.add a b m) =
      Model.roundAt fmt (val a + val b) m := by
    unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_add]
    exact Model.add_finite_roundAt fmt_ieee ha hb (bigM hr)
  exact ⟨h.1, h.2 ▸ roundM_err m _, fun g => h.2.trans (roundM_onGrid m g)⟩

theorem subM_step (ha : Fin32 a) (hb : Fin32 b) (hr : |val a - val b| ≤ 4096) :
    Fin32 (ExecFloat.Binary.sub a b m) ∧
      |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ 2 / 2 ^ 24 * |val a - val b| + 2 * (1 / 2 ^ 150) ∧
      (OnGrid (val a - val b) → val (ExecFloat.Binary.sub a b m) = val a - val b) := by
  have h : Fin32 (ExecFloat.Binary.sub a b m) ∧ val (ExecFloat.Binary.sub a b m) =
      Model.roundAt fmt (val a - val b) m := by
    unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_sub]
    exact Model.sub_finite_roundAt fmt_ieee ha hb (bigM hr)
  exact ⟨h.1, h.2 ▸ roundM_err m _, fun g => h.2.trans (roundM_onGrid m g)⟩

theorem mulM_step (ha : Fin32 a) (hb : Fin32 b) (hr : |val a * val b| ≤ 4096) :
    Fin32 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ 2 / 2 ^ 24 * |val a * val b| + 2 * (1 / 2 ^ 150) ∧
      (OnGrid (val a * val b) → val (ExecFloat.Binary.mul a b m) = val a * val b) := by
  have h : Fin32 (ExecFloat.Binary.mul a b m) ∧ val (ExecFloat.Binary.mul a b m) =
      Model.roundAt fmt (val a * val b) m := by
    unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_mul]
    exact Model.mul_finite_roundAt fmt_ieee ha hb (bigM hr)
  exact ⟨h.1, h.2 ▸ roundM_err m _, fun g => h.2.trans (roundM_onGrid m g)⟩

/-- `addM_step`, `subM_step` and `mulM_step` for results up to `2^127`. -/
theorem addM_big (ha : Fin32 a) (hb : Fin32 b) (hr : |val a + val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ 2 / 2 ^ 24 * |val a + val b| + 2 * (1 / 2 ^ 150) ∧
      (OnGrid (val a + val b) → val (ExecFloat.Binary.add a b m) = val a + val b) := by
  have h : Fin32 (ExecFloat.Binary.add a b m) ∧ val (ExecFloat.Binary.add a b m) =
      Model.roundAt fmt (val a + val b) m := by
    unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_add]
    exact Model.add_finite_roundAt fmt_ieee ha hb (bigM' hr)
  exact ⟨h.1, h.2 ▸ roundM_err m _, fun g => h.2.trans (roundM_onGrid m g)⟩

theorem subM_big (ha : Fin32 a) (hb : Fin32 b) (hr : |val a - val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.sub a b m) ∧
      |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ 2 / 2 ^ 24 * |val a - val b| + 2 * (1 / 2 ^ 150) ∧
      (OnGrid (val a - val b) → val (ExecFloat.Binary.sub a b m) = val a - val b) := by
  have h : Fin32 (ExecFloat.Binary.sub a b m) ∧ val (ExecFloat.Binary.sub a b m) =
      Model.roundAt fmt (val a - val b) m := by
    unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_sub]
    exact Model.sub_finite_roundAt fmt_ieee ha hb (bigM' hr)
  exact ⟨h.1, h.2 ▸ roundM_err m _, fun g => h.2.trans (roundM_onGrid m g)⟩

theorem mulM_big (ha : Fin32 a) (hb : Fin32 b) (hr : |val a * val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.mul a b m) ∧
      |val (ExecFloat.Binary.mul a b m) - val a * val b| ≤ 2 / 2 ^ 24 * |val a * val b| + 2 * (1 / 2 ^ 150) ∧
      (OnGrid (val a * val b) → val (ExecFloat.Binary.mul a b m) = val a * val b) := by
  have h : Fin32 (ExecFloat.Binary.mul a b m) ∧ val (ExecFloat.Binary.mul a b m) =
      Model.roundAt fmt (val a * val b) m := by
    unfold Fin32 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_mul]
    exact Model.mul_finite_roundAt fmt_ieee ha hb (bigM' hr)
  exact ⟨h.1, h.2 ▸ roundM_err m _, fun g => h.2.trans (roundM_onGrid m g)⟩

end

end Mathri.F32
