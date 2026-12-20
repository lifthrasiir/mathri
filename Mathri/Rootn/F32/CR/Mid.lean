/-
Facts for the decoding step of `rootnf_cr`:

* `smallN_iff`, `negN_iff`: the tests on `n`'s word are `|n| < 2^32` and `n < 0`;
* `wMid_spec`: `wMid c` is the word of a binary64 whose value is the midpoint `midW c`;
* `log_sep`: a real `R/2^100` away from `M` has `log2 R` at least `2^-100` away from `log2 M`;
* `log_near`: `M` within about `2^-22` (relative) of `R` has `|log2 M - log2 R| ≤ 1.45·2^-22`.
-/
module

public import Mathri.Rootn.F32.CR.Fn
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.Cvt
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The tests on `n` -/

theorem smallN_iff (n : BitVec 64) :
    (n + 0xffffffff#64).toNat < (0x1ffffffff#64).toNat ↔ |n.toInt| < 2 ^ 32 := by
  rw [BitVec.toNat_add, abs_lt, BitVec.toInt_eq_toNat_cond]
  have := n.isLt
  simp only [BitVec.toNat_ofNat]
  split_ifs with h <;> omega

theorem negN_iff (n : BitVec 64) :
    (0x7fffffffffffffff#64).toNat < n.toNat ↔ n.toInt < 0 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := n.isLt
  simp only [BitVec.toNat_ofNat]
  split_ifs with h <;> omega

/-- `(double)n` is `n` for `|n| < 2^53`. -/
theorem cvt_small {n : BitVec 64} (h : |n.toInt| < 2 ^ 53) :
    Fin64 (cvt64F n) ∧ val (cvt64F n) = n.toInt := by
  obtain ⟨f, v⟩ := cvt64_spec n
  exact ⟨f, by rw [v]; exact Mathri.F64.roundAt_of_onGrid (onGrid_int _ h)⟩

/-! ## The midpoint as a binary64 -/

private theorem w2m150_spec : Fin64 (f64w w2m150) ∧ val (f64w w2m150) = 1 / 2 ^ 150 := by
  obtain ⟨f, v⟩ := of_decodes (w := w2m150) (q := 1 / 2 ^ 150) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

set_option maxRecDepth 8000 in
/-- **The midpoint word**: `wMid c` is the word of a finite binary64 of value `midW c`. -/
theorem wMid_spec {c : BitVec 32} (hc : c.toNat < 0x7f800000) :
    ∃ md : Binary64, Fin64 md ∧ val md = midW c.toNat ∧
      (wMid c).toNat = ExecFloat.Binary.toNatBits md := by
  unfold wMid
  set k := c.toNat with hk
  by_cases hs : k < 2 ^ 23
  · rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact hs)]
    -- `(double)(2c + 1)·2^-150`
    have h2 : (c.setWidth 64 + c.setWidth 64 + 1#64).toInt = 2 * k + 1 := by
      have : (c.setWidth 64 + c.setWidth 64 + 1#64).toNat = 2 * k + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [BitVec.toInt_eq_toNat_cond, this]
      split_ifs <;> omega
    obtain ⟨cf, cv⟩ := cvt_small (n := c.setWidth 64 + c.setWidth 64 + 1#64) (by
      rw [h2]; rw [abs_of_nonneg (by omega)]; omega)
    rw [h2] at cv
    obtain ⟨pf, pv⟩ := w2m150_spec
    have hp : |val (cvt64F (c.setWidth 64 + c.setWidth 64 + 1#64)) * val (f64w w2m150)| ≤
        2 ^ (1023 : ℤ) := by
      rw [cv, pv]
      have : ((2 * k + 1 : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast (by omega : (2 * k + 1 : ℤ) ≤ 2 ^ 24)
      rw [abs_of_nonneg (by positivity)]
      calc ((2 * k + 1 : ℤ) : ℝ) * (1 / 2 ^ 150) ≤ 2 ^ 24 * (1 / 2 ^ 150) :=
            mul_le_mul_of_nonneg_right this (by norm_num)
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num
    have mf := mul_fin cf pf hp
    refine ⟨_, mf, ?_, ?_⟩
    · rw [mul_val mf, cv, pv, Mathri.F64.roundAt_of_onGrid ⟨2 * k + 1, -150, by
        rw [show (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 by norm_num], by
        rw [abs_of_nonneg (by omega)]; omega, by norm_num⟩, midW_eq]
      simp only [kW, sW, hs, ite_true]
      push_cast
      rw [show (2 : ℝ) ^ (-149 : ℤ) = 2 / 2 ^ 150 by norm_num]
      ring
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
  · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact hs)]
    set w := k * 2 ^ 29 + 0x3800000010000000 with hw
    have hwt : (c.setWidth 64 <<< 29 + 0x3800000010000000#64).toNat = w := by
      have h0 : (0x3800000010000000#64).toNat = 0x3800000010000000 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, h0, Nat.shiftLeft_eq]
      omega
    have hwf : w < 0x7ff0000000000000 := by omega
    have wf := Mathri.F64.fin_of_word hwf
    have wb := toNatBits_ofNatBits_lt w (by omega)
    refine ⟨_, wf, ?_, by rw [hwt, wb]⟩
    have h63 : w < 2 ^ 63 := by omega
    have h52 : 2 ^ 52 ≤ w % 2 ^ 63 := by omega
    rw [val_word wf (by rw [wb]; exact h52), wb, Nat.mod_eq_of_lt h63, midW_eq]
    simp only [h63, ite_true, one_mul]
    unfold wordAbs
    have hdiv : w / 2 ^ 52 = k / 2 ^ 23 + 896 := by omega
    have hmod : w % 2 ^ 52 = k % 2 ^ 23 * 2 ^ 29 + 2 ^ 28 := by omega
    rw [hdiv, hmod]
    simp only [kW, sW, hs, ite_false]
    have hA : ((2 ^ 52 + (k % 2 ^ 23 * 2 ^ 29 + 2 ^ 28) : ℕ) : ℝ) =
        2 ^ 28 * (2 ^ 24 + 2 * ((k % 2 ^ 23 : ℕ) : ℝ) + 1) := by push_cast; ring
    have hB : ((2 ^ 23 + k % 2 ^ 23 : ℕ) : ℝ) = 2 ^ 23 + ((k % 2 ^ 23 : ℕ) : ℝ) := by push_cast; ring
    have hE : (((k / 2 ^ 23 + 896 : ℕ) : ℤ) - 1075) = (((k / 2 ^ 23 : ℕ) : ℤ) - 150) + (-29) := by
      push_cast; ring
    rw [hA, hB, hE, zpow_add₀ (by norm_num)]
    generalize (2 : ℝ) ^ (((k / 2 ^ 23 : ℕ) : ℤ) - 150) = P
    generalize ((k % 2 ^ 23 : ℕ) : ℝ) = f
    rw [show (2 : ℝ) ^ (-29 : ℤ) = 1 / 2 ^ 29 by norm_num]
    ring

/-! ## Logarithms -/

private theorem ln2_lt : Real.log 2 < 7 / 10 := by
  have := Mathri.Real.ln2_mem.2
  have : (Mathri.Real.ln2Hi : ℝ) < 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
  linarith

/-- **Separation of logarithms**: `R/2^100` away from `M` is `2^-100` away in `log2`. -/
theorem log_sep {R M : ℝ} (hR : 0 < R) (hM : 0 < M) :
    (R / 2 ^ 100 ≤ R - M → 1 / 2 ^ 100 ≤ Real.logb 2 R - Real.logb 2 M) ∧
      (R / 2 ^ 100 ≤ M - R → 1 / 2 ^ 100 ≤ Real.logb 2 M - Real.logb 2 R) := by
  have hl2 := Mathri.Real.log2_pos
  have hl7 := ln2_lt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- `log(R/M) ≥ 1 - M/R ≥ 2^-100`
    rw [← Real.logb_div hR.ne' hM.ne', Real.logb, le_div_iff₀ hl2]
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hR hM)
    rw [inv_div] at h1
    have h2 : 1 / 2 ^ 100 ≤ 1 - M / R := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hR]; linarith only [h]
    have k : (1 : ℝ) / 2 ^ 100 * Real.log 2 ≤ 1 / 2 ^ 100 * (7 / 10) :=
      mul_le_mul_of_nonneg_left hl7.le (by norm_num)
    have k' : (1 : ℝ) / 2 ^ 100 * (7 / 10) ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [h1, h2, k, k']
  · rw [← Real.logb_div hM.ne' hR.ne', Real.logb, le_div_iff₀ hl2]
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hM hR)
    rw [inv_div] at h1
    -- `1 - R/M = (M - R)/M ≥ R/2^100/M`, with `M ≤ ...`: use `M ≥ R(1 + 2^-100)`
    have hMR : R * (1 + 1 / 2 ^ 100) ≤ M := by linarith only [h]
    have h2 : 1 / 2 ^ 100 / (1 + 1 / 2 ^ 100) ≤ 1 - R / M := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hM]
      have : R ≤ M / (1 + 1 / 2 ^ 100) := by rw [le_div_iff₀ (by norm_num)]; exact hMR
      have e : (1 - 1 / 2 ^ 100 / (1 + 1 / 2 ^ 100)) * M = M / (1 + 1 / 2 ^ 100) := by
        field_simp; ring
      linarith only [this, e]
    have k : (1 : ℝ) / 2 ^ 100 * Real.log 2 ≤ 1 / 2 ^ 100 * (7 / 10) :=
      mul_le_mul_of_nonneg_left hl7.le (by norm_num)
    have k' : (1 : ℝ) / 2 ^ 100 * (7 / 10) ≤ 1 / 2 ^ 100 / (1 + 1 / 2 ^ 100) := by norm_num
    linarith only [h1, h2, k, k']

/-- **Close values have close logarithms.** -/
theorem log_near {R M : ℝ} (hR : 0 < R) (h1 : R * (1 - 1 / 2 ^ 38) ≤ M)
    (h2 : M ≤ R * (1 + 1 / 2 ^ 23) ^ 2) : |Real.logb 2 M - Real.logb 2 R| ≤ 145 / 100 / 2 ^ 22 := by
  have hl2 := Mathri.Real.log2_pos
  have hl6 : 69 / 100 < Real.log 2 := by
    have := Mathri.Real.ln2_mem.1
    have : (69 / 100 : ℝ) < Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
    linarith
  have hM : 0 < M := lt_of_lt_of_le (by nlinarith) h1
  rw [← Real.logb_div hM.ne' hR.ne', Real.logb, abs_div, abs_of_pos hl2, div_le_iff₀ hl2]
  have hq : 0 < M / R := div_pos hM hR
  have u1 := Real.log_le_sub_one_of_pos hq
  have u2 := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at u2
  have k1 : M / R ≤ (1 + 1 / 2 ^ 23) ^ 2 := by rw [div_le_iff₀ hR]; linarith
  have k2 : R / M ≤ 1 / (1 - 1 / 2 ^ 38) := by
    rw [div_le_div_iff₀ hM (by norm_num)]; linarith
  have k3 : 145 / 100 / 2 ^ 22 * (69 / 100) ≤ 145 / 100 / 2 ^ 22 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl6.le (by norm_num)
  have k4 : ((1 : ℝ) + 1 / 2 ^ 23) ^ 2 - 1 ≤ 145 / 100 / 2 ^ 22 * (69 / 100) := by norm_num
  have k5 : (1 : ℝ) - 1 / (1 - 1 / 2 ^ 38) ≥ -(145 / 100 / 2 ^ 22 * (69 / 100)) := by norm_num
  rw [abs_le]
  exact ⟨by linarith only [u2, k2, k3, k5], by linarith only [u1, k1, k3, k4]⟩

end Mathri.Rootn
