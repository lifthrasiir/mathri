/-
The binary32 `trigamma` for `x > 0` is within one ulp, with no axiom (`fn_spec`): the binary64 value
is within `2^-27` of `ψ₁(x)`, relatively, `2^-28` of it from the truncated series (`psi1_large`) and
the rest from rounding (`ApM`), and it is rounded once.
-/
module

public import Mathri.Special.Trigamma.F32.P0.Fn
public import Mathri.Special.Trigamma.Spec
import Mathri.Special.Trigamma.Real
import Mathri.Special.Trigamma.F32.P0.Ap
import Mathri.F32.Cmp
import Mathri.F32.Ends
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Trigamma

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem small600 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 300 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem big600 : (2 : ℝ) ^ 300 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem sumF_eq (x : Binary64) : sumF x = sumM .nearest x := rfl

private theorem asyF_eq (x : Binary64) : asyF x = asyM .nearest x := rfl

/-! ## The function -/

/-- The last rounding. -/
private theorem last {y : Binary64} {Y v : ℝ} (hy : ApM 185 y Y) (h1 : v ≤ Y)
    (h2 : Y ≤ v + 1 / 2 ^ 28 * v) (hv : 0 < v) (hm : v ≤ 2 ^ 128 - 2 ^ 105) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - v| ≤ F32.ulp v := by
  have he := hy.err
  push_cast at he
  have hd : |val y - v| ≤ 2 ^ (-25 : ℤ) * |v| := by
    rw [abs_of_pos hv, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    have := abs_add_le (val y - Y) (Y - v)
    rw [show val y - Y + (Y - v) = val y - v by ring, abs_of_nonneg (sub_nonneg.2 h1)] at this
    linarith only [this, he, h2, hv]
  have hd2 : |val y - v| ≤ 1 / 2 ^ 26 * v := by
    have := abs_add_le (val y - Y) (Y - v)
    rw [show val y - Y + (Y - v) = val y - v by ring, abs_of_nonneg (sub_nonneg.2 h1)] at this
    linarith only [this, he, h2, hv]
  have hr : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]
    have := abs_sub_abs_le_abs_sub (val y) v
    rw [abs_of_pos hv] at this
    linarith only [this, hd2, hm, show (2 : ℝ) ^ 128 - 2 ^ 105 + 1 / 2 ^ 26 * (2 ^ 128 - 2 ^ 105) ≤
      16777215 * 2 ^ 104 by norm_num]
  obtain ⟨f, e⟩ := rnd_spec_max hy.fin hr
  exact ⟨f, e ▸ F32.faithful (hd.trans (F32.half_ulp_rel v))⟩

private theorem word_nat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
  F32.word32_toNat x

private theorem test_nat {w : ℕ} (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 1 ≤ w ∧ w < 0x7f800000 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (1 : ℕ) % 2 ^ 32 = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

private theorem not_pos_nan {x : Binary32} (h31 : 2 ^ 31 < ExecFloat.Binary.toNatBits x ∨
    2 ^ 31 - 2 ^ 23 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    ExecFloat.Binary.isNaN (triF x) = true := by
  have hw := F32.bits32_lt x
  unfold triF
  dsimp only
  rw [ite_eq_right (fun h => by have := (test_nat hw).1 h; omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [F32.word_abs_toNat _ hw] at this
      simp at this; omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [word_nat] at this
      simp at this; omega)]
  decide

/-- **`mathri_trigammaf_p0` keeps its promise.** -/
theorem fn_spec (name : String) : TrigammaSpec32 (fn name).run 0 := by
  rw [funext (fn_run name)]
  refine ⟨fun x hx h0 => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    fun x hx h0 => ?_, by decide +kernel, fun x hx => ?_⟩
  · have hw := F32.bits32_lt x
    obtain ⟨w1, w2⟩ := F32.word_pos hx h0
    have hfw := (F32.fin_iff_word x).1 hx
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := by omega
    have ha : |F32.val x| = F32.val x := abs_of_pos h0
    have hpsi := psi1_pos h0
    have hv0 : 0 < psi1 (F32.val x) := lt_trans (by positivity) hpsi
    have hmax : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    rw [abs_of_pos hv0, zpow_zero, one_mul]
    unfold triF
    simp only [sumF_eq, asyF_eq]
    rw [ite_eq_left ((test_nat hw).2 (by omega)), word_nat,
      show (0x1f800001#32).toNat = 0x1f800001 from rfl, show (0x41000000#32).toNat = 0x41000000 from rfl]
    by_cases hs : ExecFloat.Binary.toNatBits x < 0x1f800001
    · -- the overflow
      rw [ite_eq_left hs]
      have hle : F32.val x ≤ 1 / 2 ^ 64 := by
        have hc := F32.word_cmp32 hx (c := 0x1f800000) (by norm_num)
        rw [show F32.wordAbs32 0x1f800000 = 1 / 2 ^ 64 by unfold F32.wordAbs32; norm_num, hm, ha] at hc
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0x1f800000 with h | h
        · exact (hc.1 h).le
        · exact (hc.2.1 (by omega)).le
      have hbig : 2 ^ 128 ≤ 1 / F32.val x ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ h0.le hle 2
        have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 128)
        linarith only [h2, show (2 : ℝ) ^ 128 * (1 / 2 ^ 64) ^ 2 = 1 by norm_num]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · exfalso; rw [hmax] at h; linarith only [h, hpsi, hbig, show (0 : ℝ) < 2 ^ 104 by norm_num]
      · unfold Mathri.Tgamma.Ovf
        rw [ite_eq_left hv0]
        exact Or.inl (by decide +kernel)
    rw [ite_eq_right hs]
    have hlo : (1 + 1 / 2 ^ 23) / 2 ^ 64 ≤ F32.val x := by
      have hc := F32.word_cmp32 hx (c := 0x1f800001) (by norm_num)
      rw [show F32.wordAbs32 0x1f800001 = (1 + 1 / 2 ^ 23) / 2 ^ 64 by unfold F32.wordAbs32; norm_num,
        hm, ha] at hc
      rcases Nat.lt_or_ge 0x1f800001 (ExecFloat.Binary.toNatBits x) with h | h
      · exact (hc.2.2 h).le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨fx, vx⟩ := ext_spec hx
    have hx128 : F32.val x ≤ 2 ^ 128 := by
      have := F32.abs_val_lt x hx; rw [ha] at this; exact_mod_cast this.le
    have hap : ApM 0 (extF x) (F32.val x) := apm_exact fx vx
      (small600.trans (le_trans (by norm_num) hlo))
      (hx128.trans ((by norm_num : (2 : ℝ) ^ 128 ≤ 2 ^ 300).trans big600))
    -- no overflow
    have hno : psi1 (F32.val x) ≤ 2 ^ 128 - 2 ^ 105 := by
      have h1 : 1 / F32.val x ^ 2 ≤ 2 ^ 128 / (1 + 1 / 2 ^ 23) ^ 2 := by
        have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlo 2)
        refine this.trans (le_of_eq ?_)
        field_simp
      have h2 : (2 : ℝ) ^ 128 / (1 + 1 / 2 ^ 23) ^ 2 ≤ 2 ^ 128 - 2 ^ 105 - 1000 := by
        rw [div_le_iff₀ (by positivity)]; norm_num
      have h3 : psi1 (F32.val x + 1) ≤ 1000 := by
        have h4 : 1 ≤ F32.val x + 1 := by linarith only [h0]
        have hp : ∀ n : ℕ, 1 / (F32.val x + 1) ^ n ≤ 1 := fun n =>
          (div_le_one (by positivity)).2 (one_le_pow₀ h4)
        have hG := psi1_le (z := F32.val x + 1) (by linarith only [h4])
        have e : G (F32.val x + 1) = 1 / (F32.val x + 1) ^ 1 + 1 / 2 * (1 / (F32.val x + 1) ^ 2) +
            1 / 6 * (1 / (F32.val x + 1) ^ 3) - 1 / 30 * (1 / (F32.val x + 1) ^ 5) +
              1 / 42 * (1 / (F32.val x + 1) ^ 7) := by unfold G; field_simp
        have h5 : 0 ≤ 1 / (F32.val x + 1) ^ 5 := by positivity
        rw [e] at hG
        linarith only [hG, hp 1, hp 2, hp 3, hp 7, h5]
      rw [psi1_step h0]
      linarith only [h1, h2, h3]
    have key : F32.Fin32 (if ExecFloat.Binary.toNatBits x < 0x41000000 then rndF (sumM .nearest (extF x))
          else rndF (asyM .nearest (extF x))) ∧
        |F32.val (if ExecFloat.Binary.toNatBits x < 0x41000000 then rndF (sumM .nearest (extF x))
          else rndF (asyM .nearest (extF x))) - psi1 (F32.val x)| ≤ F32.ulp (psi1 (F32.val x)) := by
      have hc := F32.word_cmp32 hx (c := 0x41000000) (by norm_num)
      rw [show F32.wordAbs32 0x41000000 = 8 by unfold F32.wordAbs32; norm_num, hm, ha] at hc
      by_cases h8 : ExecFloat.Binary.toNatBits x < 0x41000000
      · rw [ite_eq_left h8]
        obtain ⟨Y, y1, y2, y3⟩ := sum_ap .nearest hap (hc.1 h8).le (le_trans (by norm_num) hlo)
        exact last y1 y2 y3 hv0 hno
      · rw [ite_eq_right h8]
        have h8' : 8 ≤ F32.val x := by
          rcases (not_lt.1 h8).eq_or_lt with h | h
          · exact (hc.2.1 h.symm).ge
          · exact (hc.2.2 h).le
        obtain ⟨l1, l2, l3, -⟩ := psi1_large h8'
        have a := asy_ap .nearest (hap.mono (by norm_num)) h8' (hx128.trans (by norm_num))
        have := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 28)
        exact last (a.mono (by norm_num)) l2 (by linarith only [l3, this]) hv0 hno
    exact ⟨fun _ => key, fun h => absurd h (not_lt.2 (by
      rw [hmax]; linarith only [hno, show (2 : ℝ) ^ 104 ≤ 2 ^ 105 by norm_num]))⟩
  · refine not_pos_nan (Or.inl ?_)
    have h1 := F32.word_neg hx h0
    rcases h1.eq_or_lt with h | h
    · exact absurd ((F32.val_word_sign x hx).2.2.2 (by rw [← h]; rfl)) h0.ne
    · exact h
  · have hn := F32.nan_ax hx
    have hw := F32.bits32_lt x
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    exact not_pos_nan (by omega)

end Mathri.Special.Trigamma
