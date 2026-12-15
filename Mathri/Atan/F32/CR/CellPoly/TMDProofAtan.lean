/-
The statement of the axiom `Mathri.TMD.atanf_cell`, proved in the kernel (`atanf_cell_proved`):
every finite binary32 `x ≥ 2^-12` is listed in `Mathri.TMD.atanfCellNear` (its lane checked with no
margin, `CertAtan.nears_ok`), lies in a region of `Mathri.Atan.F32.CR.CellPoly.CertAtan`
(`2^-12 ≤ x < 2^26`), or is at least `2^26`, where `arctan x` lies within `2^-26` below `π/2`
(`cell_large`).

The default build keeps the axiom: the certificates take about an hour of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.TMDNearAtan
public import Mathri.Atan.F32.CR.CellPoly.TMD
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Hard
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Atan.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **`x ≥ 2^26`**: `arctan x = π/2 - arctan(1/x)` lies between `π/2 - 2^-26` and `π/2`, inside the
cell `(26353589·2^-24, 26353590·2^-24)` with its margin. -/
private theorem cell_large {v : ℝ} (hv : 2 ^ 26 ≤ v) :
    g25 2140282805 < Real.arctan v - atanfCellB v ∧
      Real.arctan v + atanfCellB v < g25 (2140282805 + 1) := by
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hi0 : 0 < v⁻¹ := inv_pos.2 hv0
  have hi1 : v⁻¹ ≤ 1 / 2 ^ 26 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hv
  have ha := Real.arctan_inv_of_pos hv0
  have a1 := Real.arctan_pos.2 hi0
  have a2 := Real.arctan_le_self hi0.le
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hF : Real.arctan v = Real.pi / 2 - Real.arctan v⁻¹ := by linarith only [ha]
  have hFlo : Real.pi / 2 - 1 / 2 ^ 26 ≤ Real.arctan v := by linarith only [hF, a2, hi1]
  have hFhi : Real.arctan v < Real.pi / 2 := by linarith only [hF, a1]
  have g1 : g25 2140282805 = 26353589 / 2 ^ 24 := by unfold g25; norm_num
  have g2 : g25 (2140282805 + 1) = 26353590 / 2 ^ 24 := by unfold g25; norm_num
  unfold atanfCellB
  rw [g1, g2]
  constructor <;> norm_num at hFlo hFhi ⊢ <;> nlinarith only [hFlo, hFhi, h1, h2]

/-- A finite binary32 `x ≥ 2^-12` has a clear sign bit and the exponent field `115 … 254`:
`x = (2^23 + F)·2^(E-150)`. -/
private theorem word_of_ge (x : Binary32) (hx : Fin32 x) (h : 1 / 2 ^ 12 ≤ val x) :
    ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ 115 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ∧
      val x = ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
  have hw := bits32_lt x
  have hS : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega)
    linarith only [this, h]
  have hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by
    intro hE
    have ha := abs_val_lt_of_word32 (x := x) (by omega)
    have hb := (abs_lt.1 ha).2
    norm_num at hb
    linarith only [hb, h]
  have hv := val_of_word x hx hE0
  have hS0 : ExecFloat.Binary.toNatBits x / 2 ^ 31 ≠ 1 := by omega
  simp only [hS0, ↓reduceIte, one_mul] at hv
  refine ⟨hS, ?_, hv⟩
  by_contra hE
  have hq : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤
      2 ^ (-36 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hn : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
    have : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 24 := by omega
    exact_mod_cast this
  have : val x < 2 ^ 24 * 2 ^ (-36 : ℤ) := by
    rw [hv]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hn hq (by positivity) (by positivity)
  norm_num at this; linarith only [this, h]

/-- `2^(E-150) = 2^k/2^35`, `k = E - 115`. -/
private theorem scale_eq {E : ℕ} (hE : 115 ≤ E) :
    (2 : ℝ) ^ ((E : ℤ) - 150) = 2 ^ (E - 115) / 2 ^ 35 := by
  rw [show (E : ℤ) - 150 = ((E - 115 : ℕ) : ℤ) - 35 by omega, zpow_sub₀ (by norm_num)]; norm_num

/-- A listed input, from `CertAtan.nears_ok`. -/
private theorem near_word (x : Binary32) (hx : Fin32 x) (h : 1 / 2 ^ 12 ≤ val x) {n : ℕ}
    (hl : atanfCellNear.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    g25 n < Real.arctan (val x) ∧ Real.arctan (val x) < g25 (n + 1) := by
  obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1 (List.all_eq_true.1 CertAtan.nears_cover _ (lookup_mem hl))
  simp only [Bool.and_eq_true, beq_iff_eq] at hcw
  obtain ⟨hcw, hcn⟩ := hcw
  obtain ⟨hk, hJ, hw, hnear⟩ := CertAtan.nears_ok c hc
  rw [hcn] at hnear
  obtain ⟨-, hE, hv⟩ := word_of_ge x hx h
  rw [hv]
  generalize ExecFloat.Binary.toNatBits x = w at hcw hE hv
  subst hcw
  rw [hw] at hE ⊢
  rw [show ((c.2.2.1 + 115) * 2 ^ 23 + c.2.2.2) / 2 ^ 23 % 256 = c.2.2.1 + 115 by omega,
    show ((c.2.2.1 + 115) * 2 ^ 23 + c.2.2.2) % 2 ^ 23 = c.2.2.2 by omega,
    scale_eq (by omega), Nat.add_sub_cancel, ← mul_div_assoc]
  exact near_atan_region hk hJ hnear

/-- Every input that is not listed. -/
private theorem cell_word (x : Binary32) (hx : Fin32 x) (h : 1 / 2 ^ 12 ≤ val x)
    (hl : atanfCellNear.lookup (ExecFloat.Binary.toNatBits x) = none) :
    ∃ n : ℕ, g25 n < Real.arctan (val x) - atanfCellB (val x) ∧
      Real.arctan (val x) + atanfCellB (val x) < g25 (n + 1) := by
  obtain ⟨hS, hE, hv⟩ := word_of_ge x hx h
  by_cases hb : 153 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256
  · refine ⟨_, cell_large ?_⟩
    have hq : (2 : ℝ) ^ (3 : ℤ) ≤
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hn : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) := by
      have : 2 ^ 23 ≤ 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 := by omega
      exact_mod_cast this
    rw [hv]
    calc (2 : ℝ) ^ 26 = 2 ^ 23 * 2 ^ (3 : ℤ) := by norm_num
      _ ≤ _ := mul_le_mul hn hq (by positivity) (by positivity)
  rw [hv]
  generalize ExecFloat.Binary.toNatBits x = w at hS hE hb hl hv
  set k := w / 2 ^ 23 % 256 - 115 with hkdef
  rw [scale_eq hE, ← mul_div_assoc]
  have hJh : w % 2 ^ 23 ∉ (CertAtan.atan k).hard := by
    intro hm
    have := (CertAtan.atan_spec k (by omega)).2 _ hm
    rw [show (k + 115) * 2 ^ 23 + w % 2 ^ 23 = w by omega, hl] at this
    simp at this
  have := cell_atan_region (k := k) (by omega) (Nat.mod_lt _ (by norm_num)) hJh
  unfold atanfCellB
  exact this

end Mathri.Atan.F32.CR.CellPoly

namespace Mathri.TMD

/-- **The statement of the axiom `atanf_cell`, proved**, with no axiom beyond Lean's. -/
theorem atanf_cell_proved : AtanfCell atanfCellNear := by
  intro x hx h
  split
  · rename_i n hn; exact Mathri.Atan.F32.CR.CellPoly.near_word x hx h hn
  · rename_i hn; exact Mathri.Atan.F32.CR.CellPoly.cell_word x hx h hn

end Mathri.TMD
