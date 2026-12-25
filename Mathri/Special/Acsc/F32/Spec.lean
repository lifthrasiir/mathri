/-
**A binary32 `acsc` from a binary64 one** (`acscf_ok`): a binary64 `acsc` within `8` ulp,
rounded once to binary32, is faithful.
-/
module

public import Mathri.Special.Acsc.Spec
public import Mathri.Special.IR.Call1
import Mathri.Special.F32.Via64

@[expose] public section

namespace Mathri.Special.Acsc

open Mathri.F32 FloatLib.Floats

/-- `|acsc v|` for a binary32 `|v| ≥ 1`. -/
private theorem acscR_bounds {v : ℝ} (h1 : 1 ≤ |v|) (h2 : |v| ≤ 2 ^ 128) :
    1 / 2 ^ 200 ≤ |acscR v| ∧ |acscR v| ≤ 2 ^ 100 := by
  have key : ∀ w : ℝ, 1 ≤ w → w ≤ 2 ^ 128 → 1 / 2 ^ 200 ≤ acscR w := fun w h1 h2 => by
    have h0 : 0 < w := by linarith only [h1]
    have hi : 0 < w⁻¹ := inv_pos.2 h0
    have h := Real.arcsin_nonneg.2 hi.le
    have h3 := Real.sin_le h
    rw [Real.sin_arcsin (by linarith only [hi]) (inv_le_one_of_one_le₀ h1)] at h3
    have h4 : (1 : ℝ) / 2 ^ 128 ≤ w⁻¹ := by rw [one_div]; exact inv_anti₀ h0 h2
    exact (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 128).trans (h4.trans h3)
  constructor
  · rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at h1 h2
      exact (key v h1 h2).trans (le_abs_self _)
    · rw [abs_of_nonpos h] at h1 h2
      have e : acscR (-v) = -acscR v := by unfold acscR; rw [inv_neg, Real.arcsin_neg]
      have := key _ h1 h2
      rw [e] at this; exact this.trans (neg_le_abs _)
  · have p := Real.pi_lt_d2
    have b : (2 : ℝ) ≤ 2 ^ 100 := by norm_num
    unfold acscR
    rw [abs_le]
    constructor <;> linarith only [p, b, Real.arcsin_le_pi_div_two v⁻¹, Real.neg_pi_div_two_le_arcsin v⁻¹]

/-- **`acscf` is faithful** when `f` is within `8` ulp of `acsc`. -/
theorem acscf_ok {f : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 3) (h : AcscSpec64 f p) :
    AcscSpec32 (fun x => F64.rndF (f (F64.extF x))) 0 := by
  obtain ⟨h, e3, e4, e5, e6⟩ := h
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨k1, k2⟩ := h _ fx (by rw [vx]; exact h1)
    rw [vx] at k2
    have hb := acscR_bounds h1 (abs_bounds32 hx (by
      intro h0; rw [h0, abs_zero] at h1; linarith only [h1])).2
    refine via64_ok k1 (k2.trans ?_) hb.1 hb.2
    refine mul_le_mul_of_nonneg_right ?_ (le_trans (by positivity) (F64.ulp_ge _))
    calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hp
      _ = 8 := by norm_num
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF inf32 = F64.inf64 by decide +kernel, e3]; decide +kernel
  · show F64.rndF (f (F64.extF _)) = _
    rw [show F64.extF ninf32 = F64.ninf64 by decide +kernel, e4]; decide +kernel
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    exact rndF_nan (e5 _ fx (by rw [vx]; exact h1))
  · exact rndF_nan (e6 _ (extF_nan hx))

end Mathri.Special.Acsc
