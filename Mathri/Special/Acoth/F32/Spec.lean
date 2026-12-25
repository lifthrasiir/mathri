/-
**A binary32 `acoth` from a binary64 one** (`acothf_ok`): a binary64 `acoth` within `8` ulp,
rounded once to binary32, is faithful.
-/
module

public import Mathri.Special.Acoth.Spec
public import Mathri.Special.IR.Call1
import Mathri.Special.F32.Via64
import Mathri.F32.Class
import Mathri.Special.F64.NearU
import Mathri.F64.Class
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.Spec

@[expose] public section

namespace Mathri.Special.Acoth

open Mathri.F32 FloatLib.Floats

/-- `|acoth v|` for a binary32 `|v| > 1`. -/
private theorem acothR_bounds {v : ℝ} (h1 : 1 + 1 / 2 ^ 53 ≤ |v|) (h2 : |v| ≤ 2 ^ 128) :
    1 / 2 ^ 200 ≤ |acothR v| ∧ |acothR v| ≤ 2 ^ 100 := by
  have key : ∀ w : ℝ, 1 + 1 / 2 ^ 53 ≤ w → w ≤ 2 ^ 128 →
      1 / 2 ^ 200 ≤ acothR w ∧ acothR w ≤ 2 ^ 100 := by
    intro w h1 h2
    have w0 : 1 < w := lt_of_lt_of_le (by norm_num) h1
    have wp : 0 < w := by linarith only [w0]
    have i0 : 0 < w⁻¹ := inv_pos.2 wp
    have i1 : w⁻¹ < 1 := inv_lt_one_of_one_lt₀ w0
    unfold acothR
    rw [Mathri.Asinh.artanh_half i0.le i1]
    have e : (1 + w⁻¹) / (1 - w⁻¹) = (w + 1) / (w - 1) := by
      have : w - 1 ≠ 0 := by linarith only [w0]
      field_simp
    have hd : 0 < w - 1 := by linarith only [w0]
    have hT : 0 < (w + 1) / (w - 1) := div_pos (by linarith only [wp]) hd
    rw [e]
    constructor
    · have h := Real.one_sub_inv_le_log_of_pos hT
      have e2 : 1 - ((w + 1) / (w - 1))⁻¹ = 2 / (w + 1) := by
        have : w + 1 ≠ 0 := by linarith only [wp]
        field_simp; ring
      rw [e2] at h
      have : 1 / 2 ^ 130 ≤ 2 / (w + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith only [wp])]
        have : (2 : ℝ) ^ 130 = 4 * 2 ^ 128 := by norm_num
        linarith only [this, h2, w0]
      have e3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 130 / 2 := by norm_num
      linarith only [h, this, e3]
    · have h := Real.log_le_sub_one_of_pos hT
      have : (w + 1) / (w - 1) ≤ 2 ^ 56 := by
        rw [div_le_iff₀ hd]
        have h3 : (1 : ℝ) / 2 ^ 53 ≤ w - 1 := by linarith only [h1]
        have h4 : (2 : ℝ) ^ 56 * (1 / 2 ^ 53) = 8 := by norm_num
        have h5 : w + 1 = (w - 1) + 2 := by ring
        have h6 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2 ^ 56 - 1)
        have h7 : ((2 : ℝ) ^ 56 - 1) * (1 / 2 ^ 53) ≥ 2 := by norm_num
        linarith only [h5, h6, h7]
      have e3 : (2 : ℝ) ^ 56 ≤ 2 ^ 100 := by norm_num
      linarith only [h, this, e3]
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at h1 h2
    obtain ⟨a, b⟩ := key v h1 h2
    rw [abs_of_nonneg (le_trans (by positivity) a)]; exact ⟨a, b⟩
  · rw [abs_of_nonpos h] at h1 h2
    obtain ⟨a, b⟩ := key (-v) h1 h2
    have e : acothR v = -acothR (-v) := by
      unfold acothR; rw [inv_neg, Mathri.Asinh.artanh_odd, neg_neg]
    rw [e, abs_neg, abs_of_nonneg (le_trans (by positivity) a)]; exact ⟨a, b⟩

/-- **`acothf` is faithful** when `f` is within `8` ulp of `acoth`. -/
theorem acothf_ok {f : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 3) (h : AcothSpec64 f p) :
    AcothSpec32 (fun x => F64.rndF (f (F64.extF x))) 0 := by
  obtain ⟨h, e1, e2, e3, e4, e5, e6⟩ := h
  refine ⟨fun x hx h1 => ?_, ?_, ?_, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨k1, k2⟩ := h _ fx (by rw [vx]; exact h1)
    rw [vx] at k2
    have hb := acothR_bounds (v := val x) ?_ (abs_bounds32 hx (by
      intro h0; rw [h0, abs_zero] at h1; linarith only [h1])).2
    · refine via64_ok k1 (k2.trans ?_) hb.1 hb.2
      refine mul_le_mul_of_nonneg_right ?_ (le_trans (by positivity) (F64.ulp_ge _))
      calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
        _ = 8 := by norm_num
    · obtain ⟨n, hn⟩ := F64.exists_int_of_le (F64.onGrid_val fx) 0 (by rw [vx, zpow_zero]; exact h1.le)
      rw [vx] at hn
      have hn' : |val x| = ((|n| : ℤ) : ℝ) / 2 ^ 52 := by
        rw [hn, abs_mul, Int.cast_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((0 : ℤ) - 52))]
        norm_num; ring
      rw [hn', lt_div_iff₀ (by positivity), one_mul] at h1
      have h2 : ((2 ^ 52 : ℤ) : ℝ) < ((|n| : ℤ) : ℝ) := by
        norm_num at h1 ⊢; exact h1
      have h3 : ((2 ^ 52 + 1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast Int.cast_lt.1 h2
      rw [hn', le_div_iff₀ (by positivity)]
      refine le_trans ?_ h3
      push_cast; norm_num
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF (ExecFloat.Binary.ofNatBits 0x3f800000) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 by
      decide +kernel, e1]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF (ExecFloat.Binary.ofNatBits 0xbf800000) = ExecFloat.Binary.ofNatBits 0xbff0000000000000 by
      decide +kernel, e2]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF inf32 = F64.inf64 by decide +kernel, e3]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF ninf32 = F64.ninf64 by decide +kernel, e4]; decide +kernel
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    exact rndF_nan (e5 _ fx (by rw [vx]; exact h1))
  · exact rndF_nan (e6 _ (extF_nan hx))

end Mathri.Special.Acoth
