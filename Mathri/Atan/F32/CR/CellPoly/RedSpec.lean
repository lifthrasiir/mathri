/-
The reduction of `mathri_atanf_cr` on every word of `[2^-12, ∞)` (`acpRed_spec`): the middle
entries (`acpRed_mid`), `a < 2^-6` where `h = a` exactly, and `a ≥ 64` where `h ≈ -1/a`.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Red
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `2^(E-127) ≤ a < 2^(E-126)` for the exponent field `E`. -/
theorem acpAQ_mem (w : ℕ) :
    (2 : ℝ) ^ (((w / 2 ^ 23 : ℕ) : ℤ) - 127) ≤ (acpAQ w : ℝ) ∧
      (acpAQ w : ℝ) < 2 ^ (((w / 2 ^ 23 : ℕ) : ℤ) - 126) := by
  obtain ⟨E, hE⟩ : ∃ E, E = w / 2 ^ 23 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = w % 2 ^ 23 := ⟨_, rfl⟩
  have hF1 : F < 2 ^ 23 := by omega
  rw [acpAQ, ← hE, ← hF]
  push_cast
  have e1 : (2 : ℝ) ^ ((E : ℤ) - 127) = 2 ^ 23 * 2 ^ ((E : ℤ) - 150) := by
    rw [show (E : ℤ) - 127 = 23 + ((E : ℤ) - 150) by ring, zpow_add₀ (by norm_num)]; norm_num
  have e2 : (2 : ℝ) ^ ((E : ℤ) - 126) = 2 ^ 24 * 2 ^ ((E : ℤ) - 150) := by
    rw [show (E : ℤ) - 126 = 24 + ((E : ℤ) - 150) by ring, zpow_add₀ (by norm_num)]; norm_num
  have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 150) := by positivity
  have hF0 : (0 : ℝ) ≤ F := by positivity
  have hF1' : (F : ℝ) < 2 ^ 23 := by exact_mod_cast hF1
  rw [e1, e2]
  constructor
  · nlinarith only [hp, hF0]
  · nlinarith only [hp, hF1']

private theorem acpA_small {w : ℕ} (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x3c800000) :
    1 / 2 ^ 12 ≤ (acpAQ w : ℝ) ∧ (acpAQ w : ℝ) < 1 / 2 ^ 6 := by
  obtain ⟨h1, h2⟩ := acpAQ_mem w
  constructor
  · refine le_trans ?_ h1
    rw [show (1 : ℝ) / 2 ^ 12 = 2 ^ (-12 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · refine lt_of_lt_of_le h2 ?_
    rw [show (1 : ℝ) / 2 ^ 6 = 2 ^ (-6 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem acpA_big {w : ℕ} (hw0 : 0x42800000 ≤ w) (hw1 : w < 0x7f800000) :
    64 ≤ (acpAQ w : ℝ) ∧ (acpAQ w : ℝ) ≤ 2 ^ 128 := by
  obtain ⟨h1, h2⟩ := acpAQ_mem w
  constructor
  · refine le_trans ?_ h1
    rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · refine le_trans h2.le ?_
    rw [show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The table entry of the word `w`. -/
theorem acpTab_eq (W : ACPWords) (hlen : W.C.length = 256) {w : ℕ} (hw1 : w < 0x7f800000) :
    acpTab W.C (acpIdx (BitVec.ofNat 32 w)) =
      ExecFloat.Binary.ofNatBits (W.C.getD (acpIx w) 0).toNat := by
  have hix : acpIx w ≤ 193 := by unfold acpIx; split_ifs <;> omega
  rw [acpIdx_eq hw1, acpTab, hlen, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : acpIx w < 2 ^ 32), Nat.mod_eq_of_lt (by omega : acpIx w < 256)]

private theorem acpRed_small (m : Mode) (W : ACPWords) (hC : acpCOK W.C = true) {w : ℕ}
    (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x3c800000) :
    Fin64 (acpRedM m W (BitVec.ofNat 32 w)) ∧
      val (acpRedM m W (BitVec.ofNat 32 w)) = (acpAQ w : ℝ) := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨fa, va⟩ := acpA_spec m hw0 (by omega : w < 0x7f800000)
  obtain ⟨ha0, ha1⟩ := acpA_small hw0 hw1
  simp only [acpCOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hC
  obtain ⟨hlen, hdec⟩ := hC
  have hix : acpIx w = 0 := by unfold acpIx; rw [ite_eq_left hw1]
  obtain ⟨fc, vc⟩ := of_decodes (hdec 0 (by omega))
  have hc0 : (acpCQ 0 : ℝ) = 0 := by simp [acpCQ]
  have hcond : (BitVec.ofNat 32 w).toNat < (0x42800000#32).toNat := by
    rw [hw32]; exact lt_trans hw1 (by norm_num)
  unfold acpRedM
  dsimp only
  rw [acpTab_eq W hlen (by omega), hix, ite_eq_left hcond]
  rw [hc0] at vc
  have hab : |val (extM m (ExecFloat.Binary.ofNatBits (BitVec.ofNat 32 w).toNat))| ≤ 1 := by
    rw [va, abs_of_nonneg (by linarith only [ha0])]; linarith only [ha1]
  obtain ⟨fs, vs⟩ := subM_exact m fa fc (by rw [vc, sub_zero]; exact hab.trans (by norm_num))
    (by rw [vc, sub_zero]; exact onGrid_val fa)
  have g0 : OnGrid (0 : ℝ) := by
    have := onGrid_of_int 0 0 (by norm_num) (by norm_num)
    simpa using this
  obtain ⟨fp, vp⟩ := mulM_exact m fa fc (by rw [vc, mul_zero, abs_zero]; positivity)
    (by rw [vc, mul_zero]; exact g0)
  obtain ⟨f1, v1⟩ := of_decodes (w := wACPOne) (q := 1) (by decide +kernel)
  obtain ⟨fd, vd⟩ := addM_exact m f1 fp
    (by rw [vp, vc, mul_zero, add_zero, v1]; norm_num)
    (by rw [vp, vc, mul_zero, add_zero]; exact onGrid_val f1)
  obtain ⟨fh, vh⟩ := divM_spec m fs fd (by rw [vd, vp, vc, mul_zero, add_zero, v1]; norm_num)
    (by
      rw [vd, vp, vc, mul_zero, add_zero, v1, vs, vc, sub_zero, Rat.cast_one, div_one]
      exact hab.trans (by norm_num))
  refine ⟨fh, ?_⟩
  rw [show div64M m _ _ = ExecFloat.Binary.div _ _ m from rfl, vh, vd, vp, vc, mul_zero, add_zero,
    v1, vs, vc, sub_zero, Rat.cast_one, div_one, roundAtM_of_onGrid m (onGrid_val fa), va]

private theorem acpRed_big (m : Mode) (W : ACPWords) {w : ℕ}
    (hw0 : 0x42800000 ≤ w) (hw1 : w < 0x7f800000) :
    Fin64 (acpRedM m W (BitVec.ofNat 32 w)) ∧
      |val (acpRedM m W (BitVec.ofNat 32 w)) - -1 / (acpAQ w : ℝ)| ≤
        1 / 2 ^ 52 * |-1 / (acpAQ w : ℝ)| + 2 * η := by
  have hw32 : (BitVec.ofNat 32 w).toNat = w := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨fa, va⟩ := acpA_spec m (by omega : 0x39800000 ≤ w) hw1
  obtain ⟨ha0, ha1⟩ := acpA_big hw0 hw1
  have hcond : ¬ (BitVec.ofNat 32 w).toNat < (0x42800000#32).toNat := by
    rw [hw32]; exact not_lt.2 hw0
  unfold acpRedM
  dsimp only
  rw [ite_eq_right hcond]
  obtain ⟨f1, v1⟩ := of_decodes (w := wACPM1) (q := -1) (by decide +kernel)
  have hap : (0 : ℝ) < acpAQ w := by linarith only [ha0]
  obtain ⟨fh, eh⟩ := divM_err m f1 fa (by rw [va]; exact hap.ne')
    (by
      rw [v1, va, abs_div, abs_of_pos hap, div_le_iff₀ hap]
      push_cast
      have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) * 64 := by norm_num
      have h2 : (2 : ℝ) ^ (1023 : ℤ) * 64 ≤ 2 ^ (1023 : ℤ) * acpAQ w :=
        mul_le_mul_of_nonneg_left ha0 (by positivity)
      rw [abs_neg, abs_one]; linarith only [this, h2])
  refine ⟨fh, ?_⟩
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [v1, va, hu] at eh
  push_cast at eh
  exact eh

/-- **The reduction.** -/
theorem acpRed_spec (m : Mode) (W : ACPWords) (hC : acpCOK W.C = true) {w : ℕ}
    (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) :
    Fin64 (acpRedM m W (BitVec.ofNat 32 w)) ∧
      |val (acpRedM m W (BitVec.ofNat 32 w)) - (acpHQ w : ℝ)| ≤
        (if w < 0x3c800000 then 0 else acpδ) * |(acpHQ w : ℝ)| ∧
      1 / 2 ^ 199 ≤ |(acpHQ w : ℝ)| ∧ |(acpHQ w : ℝ)| ≤ 1 / 64 + 1 / 2 ^ 29 ∧
      (0x3c800000 ≤ w → |(acpHQ w : ℝ)| ≤ arctan (acpAQ w) / 15) ∧
      arctan (acpAQ w) = acpBase w + arctan (acpHQ w) := by
  by_cases hs : w < 0x3c800000
  · obtain ⟨fh, vh⟩ := acpRed_small m W hC hw0 hs
    obtain ⟨ha0, ha1⟩ := acpA_small hw0 hs
    have hH : (acpHQ w : ℝ) = acpAQ w := by rw [acpHQ, ite_eq_left hs]
    have hB : acpBase w = 0 := by rw [acpBase, ite_eq_left hs]
    rw [hH, hB, ite_eq_left hs, vh, sub_self, abs_zero, zero_mul, zero_add,
      abs_of_nonneg (by linarith only [ha0])]
    refine ⟨fh, le_rfl, le_trans (by norm_num) ha0, by linarith only [ha1], fun h => absurd h (by omega),
      rfl⟩
  · rw [ite_eq_right hs]
    by_cases hb : w < 0x42800000
    · obtain ⟨f, e, b1, b2, b3, b4⟩ := acpRed_mid m W hC (by omega) hb
      exact ⟨f, e, le_trans (by norm_num) b1, b2, fun _ => b3, b4⟩
    · obtain ⟨fh, eh⟩ := acpRed_big m W (by omega) hw1
      obtain ⟨ha0, ha1⟩ := acpA_big (by omega) hw1
      have hH : (acpHQ w : ℝ) = -1 / acpAQ w := by
        rw [acpHQ, ite_eq_right hs, ite_eq_right hb]; push_cast; rfl
      obtain ⟨e1, e2, e3⟩ := acp_inv_real ha0 ha1 eh
      have hap : (0 : ℝ) < acpAQ w := by linarith only [ha0]
      rw [hH]
      refine ⟨fh, e1, le_trans (by norm_num) e2, by linarith only [e3], fun _ => ?_, ?_⟩
      · -- `arctan a ≥ arctan 1 = π/4 > 15/64`
        have h1 : arctan 1 ≤ arctan (acpAQ w) := arctan_strictMono.monotone (by linarith only [ha0])
        rw [arctan_one] at h1
        have := pi_gt_three
        linarith only [h1, this, e3]
      · rw [acpBase, ite_eq_right hs, ite_eq_right hb, neg_div, arctan_neg, one_div,
          arctan_inv_of_pos hap]
        ring

end Mathri.Atan
