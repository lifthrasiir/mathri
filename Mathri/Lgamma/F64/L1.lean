/-
The cell `L1(t) ≈ log Γ(1 + t)` of the binary64 `lgamma` on `|t| ≤ 1/2`, read from the tables
`Mathri.Lgamma.F64.Data.LT` as `Mathri.Tgamma.tgGc` reads tgamma's: `y = 32·t`, `k = round(y)`,
`z = y - k`, the cell `k + 16` at `z`; within `2^-60` of `log Γ(1 + t)` (`lgGc_spec`).
-/
module

public import Mathri.Lgamma.F64.Data
public import Mathri.Tgamma.F64.MidFn
import Mathri.Tgamma.F64.MidRed
import Mathri.Lgamma.F64.Cert

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats
open Mathri.Erf (tailM erfTab dq)
open Mathri.Lgamma.F64.Data (cells LT)

set_option exponentiation.threshold 2000

/-- The coefficients' tables (64 entries, the last 31 zero). -/
def lgT : List (List (BitVec 64)) := LT.map fun r => r.map (BitVec.ofNat 64)

/-- A coefficient of the cell `i`. -/
def lgCo (j : ℕ) (i : BitVec 32) : Binary64 := f64w (erfTab (lgT.getD j []) i)

/-- The cell `i` at `z`. -/
noncomputable def lgCell (z : Binary64) (i : BitVec 32) : Binary64 × Binary64 :=
  hddM .nearest (lgCo 0 i) (lgCo 1 i) (lgCo 2 i) z
    (tailM .nearest (lgCo 3 i) z ((lgT.drop 4).map fun T => erfTab T i))

/-- The default cell. -/
def lDflt : LCell := ⟨⟨[], 0⟩, 0, 0, 0, 0, 0⟩

/-- The tables hold the cells' words; the cell `i` is centered at `(i - 16)/32`. -/
theorem lgT_ok : ((List.range 33).all fun i =>
    ((List.range 4).all fun j =>
      erfTab (lgT.getD j []) (BitVec.ofNat 32 i) == (cells.getD i lDflt).d.ws.getD j 0) &&
    (((lgT.drop 4).map fun T => erfTab T (BitVec.ofNat 32 i)) ==
      (cells.getD i lDflt).d.ws.drop 4) && (cells.getD i lDflt).k == (i : ℤ) - 16) = true := by
  decide +kernel

theorem lgCell_eq (z : Binary64) {i : ℕ} (hi : i < 33) :
    lgCell z (BitVec.ofNat 32 i) = (cells.getD i lDflt).d.eval .nearest z ∧
      (cells.getD i lDflt).k = (i : ℤ) - 16 := by
  have h := List.all_eq_true.1 lgT_ok i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, h3⟩
  unfold lgCell lgCo DCell.eval DCell.w
  rw [h1 0 (by norm_num), h1 1 (by norm_num), h1 2 (by norm_num), h1 3 (by norm_num), h2]

/-- The cell at `u` (`|u| ≤ 1/2`): `y = 32·u`, `k = round(y)`, `z = y - k`. -/
noncomputable def lgGc (u : Binary64) : Binary64 × Binary64 :=
  let y := u * f64w w32
  lgCell (y - ((y + f64w wMagic) - f64w wMagic)) (tgIdx (y + f64w wMagic))

/-- **The cell** at `u`, `|u| ≤ 1/2` on the grid of `2^-108`: within `2^-60` of `log Γ(1 + u)`. -/
theorem lgGc_spec {u : Binary64} (fu : Fin64 u) (hu : |val u| ≤ 1 / 2) {N : ℤ}
    (hN : val u = N * 2 ^ (-108 : ℤ)) :
    Fin64 (lgGc u).1 ∧ Fin64 (lgGc u).2 ∧
      |val (lgGc u).1 + val (lgGc u).2 - Real.log (Real.Gamma (1 + val u))| ≤ 1 / 2 ^ 60 ∧
      |val (lgGc u).2| ≤ 1 / 2 ^ 6 := by
  obtain ⟨fy, vy⟩ := mul32_exact fu (by linarith only [hu, abs_nonneg (val u)])
  unfold lgGc
  dsimp only
  generalize u * f64w w32 = y at fy vy ⊢
  have hy : |val y| ≤ 16 := by
    rw [vy, abs_mul]; norm_num; linarith only [hu]
  obtain ⟨k, hk, fs2, vs2, fc, vc⟩ := tg_rint fy (by linarith only [hy])
  obtain ⟨fz, vz⟩ := sub_rint_exact fy fc vc hk
  have hkb : |k| ≤ 16 := by
    have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (val y)
    rw [abs_sub_comm] at h1
    have : |(k : ℝ)| < 17 := by linarith only [h1, hk, hy]
    have : |k| < 17 := by rw [← Int.cast_abs] at this; exact_mod_cast this
    omega
  have hk' := abs_le.1 hkb
  set i := (k + 16).toNat with hi
  have hi33 : i < 33 := by omega
  have hik : (i : ℤ) = k + 16 := by omega
  have hmem : cells.getD i lDflt ∈ cells := by
    rw [List.getD_eq_getElem _ _ (by rw [F64.Data.cells_length]; exact hi33)]
    exact List.getElem_mem _
  have hok := F64.Cert.ok _ hmem
  obtain ⟨hg, hgk⟩ := lgCell_eq (y - ((y + f64w wMagic) - f64w wMagic)) hi33
  rw [tgIdx_eq fs2 vs2 hkb, hg]
  have hz : |val (y - ((y + f64w wMagic) - f64w wMagic))| ≤ 1 / 2 := by rw [vz]; exact hk
  have hz0 : val (y - ((y + f64w wMagic) - f64w wMagic)) = 0 ∨
      (2 : ℝ) ^ (-400 : ℤ) ≤ |val (y - ((y + f64w wMagic) - f64w wMagic))| := by
    have e : val (y - ((y + f64w wMagic) - f64w wMagic)) =
        ((N - k * 2 ^ 103 : ℤ) : ℝ) * 2 ^ (-103 : ℤ) := by
      rw [vz, vy, hN]; push_cast
      have h1 : (2 : ℝ) ^ (-108 : ℤ) = 2 ^ (-103 : ℤ) / 32 := by norm_num
      have h2 : (2 : ℝ) ^ 103 * 2 ^ (-103 : ℤ) = 1 := by norm_num
      rw [h1]; linear_combination (-(k : ℝ)) * h2
    rw [e]
    by_cases h0 : N - k * 2 ^ 103 = 0
    · left; rw [h0]; simp
    · right
      rw [abs_mul, abs_of_pos (two_zpow_pos _)]
      have h1 : (1 : ℝ) ≤ |((N - k * 2 ^ 103 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have h2 : (2 : ℝ) ^ (-400 : ℤ) ≤ 2 ^ (-103 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      nlinarith [two_zpow_pos (-103 : ℤ)]
  obtain ⟨g1, g2, g3, g4, -⟩ := LCell.ok_spec hok .nearest fz hz hz0
  have harg : (1 : ℝ) + ((cells.getD i lDflt).k + val (y - ((y + f64w wMagic) - f64w wMagic))) / 32 =
      1 + val u := by
    rw [hgk, vz, vy]; push_cast
    have : (i : ℝ) = k + 16 := by exact_mod_cast hik
    rw [this]; ring
  rw [harg] at g3
  exact ⟨g1, g2, g3, g4⟩

end Mathri.Lgamma
