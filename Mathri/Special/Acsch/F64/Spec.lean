/-
**The binary64 `acsch` is within `4` ulp** (`acschF_spec`), with no axiom, on any faithful `arsinh`:
the reciprocal is rounded once and `arsinh` keeps its relative error (`Mathri.F64.near_ulp`); from
`2^27` up `acsch a = 1/a` to `2^-53`, relative; below `2^-1000`, `Mathri.Special.Acsch.bigK_spec`.
-/
module

public import Mathri.Special.Acsch.F64.Fn
public import Mathri.Special.Acsch.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Class
import Mathri.Special.F32.Via64
import Mathri.Asinh.F64.Core

@[expose] public section

namespace Mathri.Special.Acsch

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w27 : Fin64 (d64 0x41a0000000000000) ∧ val (d64 0x41a0000000000000) = 2 ^ 27 := by
  have := of_decodes (w := 0x41a0000000000000) (q := 2 ^ 27) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The threshold of the tiny branch, `2^-1000`. -/
theorem wm1000 : Fin64 (d64 0x0170000000000000) ∧ val (d64 0x0170000000000000) = 2 ^ (-1000 : ℤ) := by
  have := of_decodes (w := 0x0170000000000000) (q := 1 / 2 ^ 1000) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2, zpow_neg, one_div]; push_cast; norm_cast

/-- **`acsch a`** for a finite `a > 0`. -/
theorem acschK_spec {A : Binary64 → Binary64} (hA : Mathri.Asinh.AsinhSpec64 A 0) {a : Binary64}
    (fa : Fin64 a) (h0 : 0 < val a) :
    Fin64 (acschK A a) ∧ |val (acschK A a) - Real.arsinh (val a)⁻¹| ≤ 4 * ulp (Real.arsinh (val a)⁻¹) := by
  have hi : 0 < (val a)⁻¹ := inv_pos.2 h0
  unfold acschK
  split_ifs with h h'
  · rw [lt_iff fa wm1000.1, wm1000.2] at h'
    refine bigK_spec hA fa h0 h' ?_
    obtain ⟨g1, g2⟩ := arsinh_log hi
    have e : 2 * (val a)⁻¹ = 2 / val a := by rw [div_eq_mul_inv]
    rw [e] at g1 g2
    have : 1 / (2 / val a) ≤ 1 / 2 ^ 60 := by
      rw [one_div_div]
      have := h'.le.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1000 : ℤ) ≤ -60))
      rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num] at this
      linarith only [this, h0]
    rw [abs_le]; constructor <;> linarith only [g1, g2, this, hi]
  · rw [lt_iff fa w27.1, w27.2] at h
    rw [lt_iff fa wm1000.1, wm1000.2, not_lt] at h'
    have t1 : (val a)⁻¹ ≤ 2 ^ (1000 : ℤ) := by
      have := inv_anti₀ (by positivity) h'
      rwa [← zpow_neg, neg_neg] at this
    have t0 : 1 / 2 ^ 27 ≤ (val a)⁻¹ := by rw [one_div]; exact inv_anti₀ h0 h.le
    have f : Fin64 (d64 0x3ff0000000000000 / a) := div_fin w1.1 fa h0.ne' (by
      rw [w1.2, one_div, abs_of_pos hi]
      exact t1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have v := div_val fa f
    rw [w1.2, one_div] at v
    have n : NearU (1 + 1 / 2 ^ 40) (val (d64 0x3ff0000000000000 / a)) (val a)⁻¹ := by
      rw [v]
      refine near_rn (le_trans ?_ (t0.trans (le_abs_self _)))
      rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨fy, ey⟩ := hA.1 _ f
    rw [zpow_zero, one_mul] at ey
    refine ⟨fy, (near_ulp Mathri.Real.subHom_arsinh (by norm_num) (by norm_num) hi.le n ey).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) (ulp_ge _))
  · rw [lt_iff fa w27.1, w27.2, not_lt] at h
    have ht : (val a)⁻¹ ≤ 1 / 2 ^ 26 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) ((by norm_num : (2 : ℝ) ^ 26 ≤ 2 ^ 27).trans h)
    have f : Fin64 (d64 0x3ff0000000000000 / a) := div_fin w1.1 fa h0.ne' (by
      rw [w1.2, one_div, abs_of_pos hi]
      exact ht.trans ((by norm_num : (1 : ℝ) / 2 ^ 26 ≤ 2 ^ (0 : ℤ)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
    refine ⟨f, ?_⟩
    rw [div_val fa f, w1.2, one_div]
    exact small_ulp (Mathri.Asinh.asinh_tiny_real (by rwa [abs_of_pos hi]))

theorem acschR_neg (v : ℝ) : acschR (-v) = -acschR v := by
  unfold acschR; rw [inv_neg, Real.arsinh_neg]

private theorem w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := zero64_spec

/-- **`acsch` is within `4` ulp**, with no axiom. -/
theorem acschF_spec {A : Binary64 → Binary64} (hA : Mathri.Asinh.AsinhSpec64 A 0) :
    AcschSpec64 (acschF A) 2 := by
  refine ⟨fun x hx h1 => ?_, rfl, rfl, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    have hp := abs_pos.2 h1
    unfold acschF
    rw [ite_eq_left ((lt_iff w0.1 fa).2 (by rw [w0.2, va]; exact hp))]
    have k := acschK_spec hA fa (by rw [va]; exact hp)
    rw [va] at k
    have := odd_shell (g := acschR) acschR_neg hx k.1 k.2
    rwa [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num] at this
  · unfold acschF acschK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold acschF acschK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · have hn := absW_nan hx
    unfold acschF
    rw [ite_eq_right (lt_nan_right hn), ite_eq_right ?_]
    · exact sp64_isNaN_nan
    · intro h
      have e : d64 (absW x).toNat = d64 0 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits (d64 (absW x).toNat), ← sp64_bits, h]; rfl
      rw [e] at hn; exact absurd w0.1 (nan_not_fin hn)

end Mathri.Special.Acsch
