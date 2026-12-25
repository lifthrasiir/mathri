/-
**A binary32 `acsch` from a binary64 one** (`acschf_ok`): a binary64 `acsch` within `8` ulp,
rounded once to binary32, is faithful.
-/
module

public import Mathri.Special.Acsch.Spec
public import Mathri.Special.IR.Call1
import Mathri.Special.F32.Via64
import Mathri.Special.F64.NearU
import Mathri.Real.Log2
import Mathri.Special.Acsch.F64.Big

@[expose] public section

namespace Mathri.Special.Acsch

open Mathri.F32 FloatLib.Floats

/-- `|acsch v|` for a nonzero binary32 `v`. -/
private theorem acschR_bounds {v : ℝ} (h1 : 1 / 2 ^ 149 ≤ |v|) (h2 : |v| ≤ 2 ^ 128) :
    1 / 2 ^ 200 ≤ |acschR v| ∧ |acschR v| ≤ 2 ^ 100 := by
  have hp : 0 < |v| := lt_of_lt_of_le (by positivity) h1
  have ht : 0 < |v|⁻¹ := inv_pos.2 hp
  have e : |acschR v| = Real.arsinh |v|⁻¹ := by
    unfold acschR
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at ht ⊢; exact abs_of_nonneg (Real.arsinh_nonneg_iff.2 ht.le)
    · rw [abs_of_nonpos h] at ht ⊢
      rw [inv_neg, Real.arsinh_neg]
      exact abs_of_nonpos (Real.arsinh_nonpos_iff.2 (by rw [inv_neg] at ht; linarith only [ht]))
  rw [e]
  have t0 : 1 / 2 ^ 128 ≤ |v|⁻¹ := by rw [one_div]; exact inv_anti₀ hp h2
  have t1 : |v|⁻¹ ≤ 2 ^ 149 := by
    have := inv_anti₀ (by positivity) h1; rwa [one_div, inv_inv] at this
  constructor
  · -- `arsinh` is subhomogeneous: `arsinh t ≥ 2^-128·arsinh 1`
    have h := Mathri.Real.subHom_arsinh.sub (c := 1 / 2 ^ 128) (t := 1) (by positivity)
      (by norm_num) zero_le_one
    have h' := Mathri.Real.subHom_arsinh.mono (a := 1 / 2 ^ 128 * 1) (b := |v|⁻¹) (by positivity)
      (by rw [mul_one]; exact t0)
    have h3 := (arsinh_log one_pos).1
    rw [mul_one] at h3
    have h4 := Mathri.Real.log2_gt
    have h5 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 128 * (6931 / 10000) := by norm_num
    have h6 := mul_le_mul_of_nonneg_left (h4.le.trans h3) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 128)
    linarith only [h, h', h5, h6]
  · have h := (arsinh_log ht).2
    have h2t : 0 < 2 * |v|⁻¹ := by linarith only [ht]
    have h3 := Real.log_le_log h2t (show 2 * |v|⁻¹ ≤ 2 ^ (150 : ℕ) by
      rw [show (2 : ℝ) ^ (150 : ℕ) = 2 * 2 ^ 149 by norm_num]; linarith only [t1])
    rw [Real.log_pow] at h3
    push_cast at h3
    have h4 := Mathri.Real.log2_lt
    have h5 : 1 / (2 * |v|⁻¹) ≤ 2 ^ 127 := by
      rw [div_le_iff₀ h2t]
      rw [div_le_iff₀ (by positivity)] at t0
      have : (2 : ℝ) ^ 128 = 2 * 2 ^ 127 := by norm_num
      linarith only [this, t0]
    -- a small `t`: `arsinh t ≤ arsinh 1`
    rcases le_total (|v|⁻¹) 1 with h6 | h6
    · have h7 := Mathri.Real.subHom_arsinh.mono ht.le h6
      have h8 := (arsinh_log one_pos).2
      have h9 : (2 : ℝ) ≤ 2 ^ 100 := by norm_num
      norm_num at h8
      linarith only [h7, h8, h4, h9]
    · have h7 : 1 / (2 * |v|⁻¹) ≤ 1 := by rw [div_le_one h2t]; linarith only [h6]
      norm_num at h h3 h7 ⊢
      linarith only [h, h3, h4, h7]

/-- **`acschf` is faithful** when `f` is within `8` ulp of `acsch`. -/
theorem acschf_ok {f : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 3) (h : AcschSpec64 f p) :
    AcschSpec32 (fun x => F64.rndF (f (F64.extF x))) 0 := by
  obtain ⟨h, e1, e2, e3, e4, e5⟩ := h
  refine ⟨fun x hx h1 => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨k1, k2⟩ := h _ fx (by rw [vx]; exact h1)
    rw [vx] at k2
    obtain ⟨a1, a2⟩ := abs_bounds32 hx h1
    have hb := acschR_bounds a1 a2
    refine via64_ok k1 (k2.trans ?_) hb.1 hb.2
    refine mul_le_mul_of_nonneg_right ?_ (le_trans (by positivity) (F64.ulp_ge _))
    calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
      _ = 8 := by norm_num
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF zero32 = F64.zero64 by decide +kernel, e1]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF (ExecFloat.Binary.ofNatBits 0x80000000) =
      ExecFloat.Binary.ofNatBits 0x8000000000000000 by decide +kernel, e2]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF inf32 = F64.inf64 by decide +kernel, e3]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF ninf32 = F64.ninf64 by decide +kernel, e4]; decide +kernel
  · exact rndF_nan (e5 _ (extF_nan hx))

end Mathri.Special.Acsch
