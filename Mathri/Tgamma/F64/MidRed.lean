/-
The reduction and the cell of the binary64 `tgamma` (`Mathri.Tgamma.tgMid`, and the reflection
from `-184`) on `2^-56 ≤ |x| ≤ 2^51`: `n = round(x)`, `t = x - n` exact, and the cell's `s + l`
within `2^-57` of `Γ(1 + t)`, relative (`tgRed_spec`); the cell at any `|u| ≤ 1/2` (`tgGc_spec`).
-/
module

public import Mathri.Tgamma.F64.MidFn
import Mathri.Tgamma.F64.Cert

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (dq)
open Mathri.Tgamma.F64.Data (cells)

set_option exponentiation.threshold 2000

/-- The cells' levels, centers and radii. -/
theorem cells_meta : ((List.range 33).all fun i =>
    (cells.getD i gDflt).L == 1 && dq (cells.getD i gDflt).c == (i : ℚ) - 16 &&
      (cells.getD i gDflt).d.R == 1 / 2) = true := by
  decide +kernel

/-- The index of `RN(y + 1.5·2^52)` holding `k + 1.5·2^52`, `|k| ≤ 16`. -/
theorem tgIdx_eq {s : Binary64} (fs : Fin64 s) {k : ℤ} (hs : val s = k + 6755399441055744)
    (hk : |k| ≤ 16) : tgIdx s = BitVec.ofNat 32 (k + 16).toNat := by
  have hk' := abs_le.1 hk
  have h := toNatBits_int s fs (k + 6755399441055744) (by rw [hs]; push_cast; ring)
    (by omega) (by omega)
  have h2 : (ExecFloat.Binary.toNatBits s : ℤ) % 4294967296 = (k + 16 + 4294967280) % 4294967296 := by
    have e : (ExecFloat.Binary.toNatBits s : ℤ) % 4294967296 =
        (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 % 4294967296 :=
      (Int.emod_emod_of_dvd _ (by norm_num)).symm
    rw [e, h]; omega
  unfold tgIdx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hlt := toNatBits_lt64 s
  omega

/-- **The cell** at `u`, `|u| ≤ 1/2` on the grid of `2^-108`: within `2^-57` of `Γ(1 + u)`,
relative. -/
theorem tgGc_spec {u : Binary64} (fu : Fin64 u) (hu : |val u| ≤ 1 / 2) {N : ℤ}
    (hN : val u = N * 2 ^ (-108 : ℤ)) :
    Fin64 (tgGc u).1 ∧ Fin64 (tgGc u).2 ∧
      |val (tgGc u).1 + val (tgGc u).2 - Real.Gamma (1 + val u)| ≤
        1 / 2 ^ 57 * Real.Gamma (1 + val u) ∧
      |val (tgGc u).2| ≤ 1 / 2 ^ 6 ∧ 1 / 2 ≤ Real.Gamma (1 + val u) ∧ |val (tgGc u).1| ≤ 5 := by
  obtain ⟨fy, vy⟩ := mul32_exact fu (by linarith only [hu, abs_nonneg (val u)])
  unfold tgGc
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
  have hmeta := List.all_eq_true.1 cells_meta i (List.mem_range.2 hi33)
  simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
  obtain ⟨⟨hL, hc⟩, hR⟩ := hmeta
  have hmem : cells.getD i gDflt ∈ cells := by
    rw [List.getD_eq_getElem _ _ (by rw [F64.Data.cells_length]; exact hi33)]
    exact List.getElem_mem _
  have hok := F64.Cert.ok _ hmem
  have hg : tgCell (y - ((y + f64w wMagic) - f64w wMagic)) (tgIdx (y + f64w wMagic)) =
      (cells.getD i gDflt).d.eval .nearest (y - ((y + f64w wMagic) - f64w wMagic)) := by
    rw [tgIdx_eq fs2 vs2 hkb]; exact tgCell_eq _ hi33
  -- the cell's conditions
  have hz : |val (y - ((y + f64w wMagic) - f64w wMagic))| ≤ (cells.getD i gDflt).d.R := by
    rw [vz, hR]; push_cast; exact hk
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
  have hcz : |(dq (cells.getD i gDflt).c : ℝ) + val (y - ((y + f64w wMagic) - f64w wMagic))| ≤ 16 := by
    rw [hc, vz]; push_cast
    rw [show ((i : ℝ) - 16 + (val y - k)) = val y by
      have : (i : ℝ) = k + 16 := by exact_mod_cast hik
      rw [this]; ring]
    exact hy
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := GCell.ok_spec hok .nearest fz hz hz0 hcz
  have harg : ((cells.getD i gDflt).L : ℝ) + (dq (cells.getD i gDflt).c +
      val (y - ((y + f64w wMagic) - f64w wMagic))) / 32 = 1 + val u := by
    rw [hL, hc, vz, vy]; push_cast
    have : (i : ℝ) = k + 16 := by exact_mod_cast hik
    rw [this]; ring
  rw [harg] at g3 g5
  rw [hg]
  have hgB : (gB : ℝ) = 1 / 2 ^ 57 := by unfold gB; push_cast; ring
  rw [hgB] at g3
  exact ⟨g1, g2, g3, g4, g5, g6⟩

/-- **The reduction and the cell.** -/
theorem tgRed_spec {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 56 ≤ |val x|) (hx : |val x| ≤ 2 ^ 51) :
    ∃ n : ℤ, |val x - n| ≤ 1 / 2 ∧ Fin64 (tgR x) ∧ val (tgR x) = n ∧
      Fin64 (tgTt x) ∧ val (tgTt x) = val x - n ∧
      Fin64 (tgG x).1 ∧ Fin64 (tgG x).2 ∧
        |val (tgG x).1 + val (tgG x).2 - Real.Gamma (1 + (val x - n))| ≤
          1 / 2 ^ 57 * Real.Gamma (1 + (val x - n)) ∧
        |val (tgG x).2| ≤ 1 / 2 ^ 6 ∧ 1 / 2 ≤ Real.Gamma (1 + (val x - n)) ∧
        |val (tgG x).1| ≤ 5 := by
  obtain ⟨n, hn, fs, -, fr, vr⟩ := tg_rint fx hx
  obtain ⟨ft, vt⟩ := sub_rint_exact fx fr vr hn
  refine ⟨n, hn, fr, vr, ft, vt, ?_⟩
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fx) (-56) (by
    rw [show (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 by norm_num]; exact hx0)
  have := tgGc_spec ft (by rw [vt]; exact hn) (N := N - n * 2 ^ 108) (by
    rw [vt, hN]; push_cast
    have h2 : (2 : ℝ) ^ 108 * 2 ^ (-108 : ℤ) = 1 := by norm_num
    linear_combination (-(n : ℝ)) * h2)
  rw [vt] at this
  exact this

end Mathri.Tgamma
