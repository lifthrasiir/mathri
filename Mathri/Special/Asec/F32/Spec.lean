/-
**A binary32 `asec` from a binary64 one** (`asecf_ok`): a binary64 `asec` within `8` ulp,
rounded once to binary32, is faithful.
-/
module

public import Mathri.Special.Asec.Spec
public import Mathri.Special.IR.Call1
import Mathri.Special.F32.Via64

@[expose] public section

namespace Mathri.Special.Asec

open Mathri.F32 FloatLib.Floats

/-- `asec v` for a binary32 `|v| ≥ 1` other than `1`. -/
private theorem asecR_bounds {v : ℝ} (h2 : v ≤ 1 → v < 0)
    (h3 : 1 < v → 1 + 1 / 2 ^ 52 ≤ v) : 1 / 2 ^ 200 ≤ |asecR v| ∧ |asecR v| ≤ 2 ^ 100 := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  have b : (4 : ℝ) ≤ 2 ^ 100 := by norm_num
  have n := Real.arccos_nonneg v⁻¹
  unfold asecR
  rw [abs_of_nonneg n]
  refine ⟨?_, by linarith only [p4, b, Real.arccos_le_pi v⁻¹]⟩
  rcases le_or_gt v 1 with h | h
  · have hv := h2 h
    have : Real.pi / 2 ≤ Real.arccos v⁻¹ := by
      rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (inv_nonpos.2 hv.le)
    have b2 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
    linarith only [this, p3, b2]
  · -- `1 - θ²/2 ≤ cos θ = 1/v`, and `θ ≥ θ²/4`
    have hv := h3 h
    have h0 : 0 < v := by linarith only [h]
    have c := Real.one_sub_sq_div_two_le_cos (x := Real.arccos v⁻¹)
    have i1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
    rw [Real.cos_arccos (by linarith only [inv_pos.2 h0]) i1] at c
    have i2 : v⁻¹ ≤ (1 + 1 / 2 ^ 52 : ℝ)⁻¹ := inv_anti₀ (by positivity) hv
    have i3 : (1 + 1 / 2 ^ 52 : ℝ)⁻¹ ≤ 1 - 1 / 2 ^ 53 := by norm_num
    have q : Real.arccos v⁻¹ ^ 2 ≤ 4 * Real.arccos v⁻¹ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [p4, Real.arccos_le_pi v⁻¹]) n
    have b2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 53 / 2 := by norm_num
    linarith only [c, i2, i3, q, b2]

/-- **`asecf` is faithful** when `f` is within `8` ulp of `asec`. -/
theorem asecf_ok {f : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 3) (h : AsecSpec64 f p) :
    AsecSpec32 (fun x => F64.rndF (f (F64.extF x))) 0 := by
  obtain ⟨h, e1, e3, e4, e5, e6⟩ := h
  refine ⟨fun x hx h1 hne => ?_, ?_, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨k1, k2⟩ := h _ fx (by rw [vx]; exact h1) (by rw [vx]; exact hne)
    rw [vx] at k2
    have hb := asecR_bounds (fun c => by
        by_contra hc
        rw [abs_of_nonneg (not_lt.1 hc)] at h1; exact hne (le_antisymm c h1)) (fun c => by
        obtain ⟨n, hn⟩ := F64.exists_int_of_le (F64.onGrid_val fx) 0 (by rw [vx, zpow_zero]; exact h1)
        rw [vx, show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hn
        have a1 : (2 : ℝ) ^ 52 < n := by rw [hn] at c; linarith only [c]
        have b1 : (2 : ℤ) ^ 52 < n := by exact_mod_cast a1
        have b2 : (2 : ℤ) ^ 52 + 1 ≤ n := b1
        have a2 : (2 : ℝ) ^ 52 + 1 ≤ n := by exact_mod_cast b2
        rw [hn]; linarith only [a2])
    refine via64_ok k1 (k2.trans ?_) hb.1 hb.2
    refine mul_le_mul_of_nonneg_right ?_ (le_trans (by positivity) (F64.ulp_ge _))
    calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
      _ = 8 := by norm_num
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF (ExecFloat.Binary.ofNatBits 0x3f800000) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 by
      decide +kernel, e1]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF inf32 = F64.inf64 by decide +kernel, e3]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF ninf32 = F64.ninf64 by decide +kernel, e4]; decide +kernel
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    exact rndF_nan (e5 _ fx (by rw [vx]; exact h1))
  · exact rndF_nan (e6 _ (extF_nan hx))

end Mathri.Special.Asec
