/-
**A binary32 `asech` from a binary64 one** (`asechf_ok`): a binary64 `asech` within `8` ulp,
rounded once to binary32, is faithful.
-/
module

public import Mathri.Special.Asech.Spec
public import Mathri.Special.IR.Call1
import Mathri.Special.F32.Via64
import Mathri.Special.F64.NearU
import Mathri.F32.Class
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Asech

open Mathri.F32 FloatLib.Floats

/-- `asech v` for a binary32 `0 < v < 1`. -/
private theorem asechR_bounds {v : ℝ} (h1 : 1 / 2 ^ 149 ≤ v) (h2 : v ≤ 1 - 1 / 2 ^ 24) :
    1 / 2 ^ 200 ≤ |asechR v| ∧ |asechR v| ≤ 2 ^ 100 := by
  have hp : 0 < v := lt_of_lt_of_le (by positivity) h1
  have hv1 : v < 1 := lt_of_le_of_lt h2 (by norm_num)
  have t1 : 1 < v⁻¹ := (one_lt_inv₀ hp).2 hv1
  have hs : Real.sqrt (v⁻¹ ^ 2 - 1) ≤ v⁻¹ :=
    Real.sqrt_le_iff.2 ⟨by linarith only [t1], by linarith only⟩
  have hX : 1 + 1 / 2 ^ 24 ≤ v⁻¹ + Real.sqrt (v⁻¹ ^ 2 - 1) := by
    have h := Real.sqrt_nonneg (v⁻¹ ^ 2 - 1)
    have : 1 + 1 / 2 ^ 24 ≤ v⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hp]
      refine h2.trans ?_
      rw [le_inv_comm₀ (by norm_num) (by positivity)]; norm_num
    linarith only [h, this]
  have hX0 : 0 < v⁻¹ + Real.sqrt (v⁻¹ ^ 2 - 1) := lt_of_lt_of_le (by positivity) hX
  have e : asechR v = Real.log (v⁻¹ + Real.sqrt (v⁻¹ ^ 2 - 1)) := by
    rw [← Real.exp_arcosh t1.le, Real.log_exp]; rfl
  have a := Real.one_sub_inv_le_log_of_pos hX0
  have a' : 1 - (1 + 1 / 2 ^ 24 : ℝ)⁻¹ ≤ 1 - (v⁻¹ + Real.sqrt (v⁻¹ ^ 2 - 1))⁻¹ :=
    sub_le_sub_left (inv_anti₀ (by positivity) hX) _
  have a2 : (1 : ℝ) / 2 ^ 200 ≤ 1 - (1 + 1 / 2 ^ 24 : ℝ)⁻¹ := by norm_num
  have low := a2.trans (a'.trans a)
  rw [e, abs_of_nonneg (le_trans (by positivity) low)]
  refine ⟨low, ?_⟩
  have b := Real.log_le_log hX0 (show v⁻¹ + Real.sqrt (v⁻¹ ^ 2 - 1) ≤ 2 ^ (150 : ℕ) by
    have := inv_anti₀ (by positivity) h1
    rw [one_div, inv_inv] at this
    rw [show (2 : ℝ) ^ (150 : ℕ) = 2 * 2 ^ 149 by norm_num]; linarith only [this, hs])
  rw [Real.log_pow] at b
  push_cast at b
  have l := Real.log_two_lt_d9
  norm_num at b l ⊢
  linarith only [b, l]

/-- **`asechf` is faithful** when `f` is within `8` ulp of `asech`. -/
theorem asechf_ok {f : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 3) (h : AsechSpec64 f p) :
    AsechSpec32 (fun x => F64.rndF (f (F64.extF x))) 0 := by
  obtain ⟨h, e1, e2, e3⟩ := h
  refine ⟨fun x hx h0 h1 => ?_, ?_, fun x hx h0 => ?_, fun x hx => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨k1, k2⟩ := h _ fx (by rw [vx]; exact h0) (by rw [vx]; exact h1)
    rw [vx] at k2
    obtain ⟨a1, -⟩ := abs_bounds32 hx h0.ne'
    rw [abs_of_pos h0] at a1
    have a2 : val x ≤ 1 - 1 / 2 ^ 24 := by
      have w : Fin32 (ExecFloat.Binary.ofNatBits 0x3f7fffff : Binary32) := by decide
      by_contra hc
      rw [not_le] at hc
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-1) (by
        rw [abs_of_pos h0]; refine le_trans ?_ hc.le; norm_num)
      rw [show (2 : ℝ) ^ ((-1 : ℤ) - 23) = 1 / 2 ^ 24 by norm_num] at hn
      have b1 : (n : ℝ) < 2 ^ 24 := by rw [hn] at h1; linarith only [h1]
      have b2 : (2 : ℝ) ^ 24 - 1 < n := by rw [hn] at hc; linarith only [hc]
      have b1' : n < 2 ^ 24 := by exact_mod_cast b1
      have b2' : (2 : ℤ) ^ 24 - 1 < n := by exact_mod_cast b2
      omega
    have hb := asechR_bounds a1 a2
    refine via64_ok k1 (k2.trans ?_) hb.1 hb.2
    refine mul_le_mul_of_nonneg_right ?_ (le_trans (by positivity) (F64.ulp_ge _))
    calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
      _ = 8 := by norm_num
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF (ExecFloat.Binary.ofNatBits 0x3f800000) =
      ExecFloat.Binary.ofNatBits 0x3ff0000000000000 by decide +kernel, e1]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    obtain ⟨fx, vx⟩ := F64.ext_spec hx
    rw [e2 _ fx (by rw [vx]; exact h0)]; decide +kernel
  · refine rndF_nan (e3 _ fun h => hx ?_)
    rcases cases32 x with c | c | c | c
    · obtain ⟨fx, vx⟩ := F64.ext_spec c
      rw [vx] at h; exact ⟨c, h.2⟩
    · rw [c] at h; exact absurd h.1 (by decide +kernel)
    · rw [c] at h; exact absurd h.1 (by decide +kernel)
    · exact absurd h.1 (F64.nan_not_fin (extF_nan c))

end Mathri.Special.Asech
