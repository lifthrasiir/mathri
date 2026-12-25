/-
**The binary64 `acsc_p0` is faithful** (`acscF_spec`), with no axiom, given the contract of the `atan`
core (`Mathri.Atan.A64KerOK`): the core on the reduced argument is within `2^-55`, relative, of
`arctan S` or `arctan(1/S)` (`redK_spec`), and `arcsin(1/a) = arctan(1/S) = π/2 - arctan S`; from `2^27`
up `acsc a = 1/a` to `2^-54`, relative.
-/
module

public import Mathri.Special.Acsc.F64.P0.Fn
public import Mathri.Special.Acsc.Spec
import Mathri.Special.Acsc.F64.Spec
import Mathri.F64.Class
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Special.Acsc.P0

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem w27 : Fin64 (d64 0x41a0000000000000) ∧ val (d64 0x41a0000000000000) = 2 ^ 27 := by
  have := of_decodes (w := 0x41a0000000000000) (q := 2 ^ 27) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `RN(π/2)` is within an ulp of anything within `2^-53` of `π/2`. -/
theorem pi2_ulp {F : ℝ} (h : |F - Real.pi / 2| ≤ 1 / 2 ^ 53) : |val (d64 wPI2h) - F| ≤ ulp F := by
  obtain ⟨-, k⟩ := sp64_pi2
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨k1, k2⟩ := abs_le.1 k
  have p3 := Real.pi_gt_three
  have hs : (1 : ℝ) / 2 ^ 53 ≤ 1 / 2 := by norm_num
  have u := ulp_ge_pow (v := F) (E := 0) (by
    rw [abs_of_pos (by linarith only [h1, p3, hs]), zpow_zero]; linarith only [h1, p3, hs])
  refine le_trans ?_ u
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 53 + 1 / 2 ^ 53 by norm_num, abs_le]
  constructor <;> linarith only [h1, h2, k1, k2]

/-- `|t - arcsin t| ≤ arcsin t/2^54` for `0 ≤ t ≤ 2^-27`. -/
theorem arcsin_tiny {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2 ^ 27) :
    t ≤ Real.arcsin t ∧ Real.arcsin t ≤ t * (1 + 1 / 2 ^ 54) := by
  have ht1 : t ≤ 1 := h1.trans (by norm_num)
  constructor
  · have h := Real.sin_le (Real.arcsin_nonneg.2 h0)
    rwa [Real.sin_arcsin (by linarith only [h0]) ht1] at h
  · rcases h0.eq_or_lt with rfl | hp
    · simp
    set y := t * (1 + 1 / 2 ^ 54) with hy
    have y0 : 0 < y := by positivity
    have y2 : y ≤ 11 / 10 * t := by
      rw [hy, mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) h0
    have y3 : y ≤ 1 := by linarith only [y2, h1, (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1 / 2)]
    have hpi := Real.pi_gt_three
    refine (Real.arcsin_le_iff_le_sin ⟨by linarith only [h0], ht1⟩
      ⟨by linarith only [y0, hpi], by linarith only [y3, hpi]⟩).2 ?_
    have hs := Real.sin_gt_sub_cube y0
    have c : y ^ 3 / 6 ≤ t / 2 ^ 54 := by
      have k := pow_le_pow_left₀ y0.le y2 3
      have k2 := pow_le_pow_left₀ h0 h1 2
      have k3 := mul_le_mul_of_nonneg_left k2 h0
      have e : (11 / 10 * t) ^ 3 = 1331 / 1000 * (t * t ^ 2) := by ring
      rw [e] at k
      have e2 : ((1 : ℝ) / 2 ^ 27) ^ 2 = 1 / 2 ^ 54 := by norm_num
      rw [e2] at k3
      linarith only [k, k3, h0]
    have e3 : y = t + t / 2 ^ 54 := by rw [hy]; ring
    linarith only [hs, c, e3]

/-- `arctan(1/S) = π/2 - arctan S`. -/
theorem arctan_inv' {R : ℝ} (h : 0 < R) : Real.arctan R⁻¹ = Real.pi / 2 - Real.arctan R :=
  Real.arctan_inv_of_pos h

theorem radR_pos {v : ℝ} (h : 1 < v) : 0 < radR v :=
  Real.sqrt_pos.2 (mul_pos (by linarith only [h]) (by linarith only [h]))

/-- **`acsc a`** for a finite `a ≥ 1`. -/
theorem acscK_spec {W : A64Words} (hK : A64KerOK W) {a : Binary64} (fa : Fin64 a) (h1 : 1 ≤ val a) :
    Fin64 (acscK W a) ∧ |val (acscK W a) - Real.arcsin (val a)⁻¹| ≤ ulp (Real.arcsin (val a)⁻¹) := by
  have h0 : 0 < val a := by linarith only [h1]
  unfold acscK
  by_cases h : a < d64 0x41a0000000000000
  · rw [ite_eq_left h]
    rw [lt_iff fa w27.1, w27.2] at h
    by_cases h' : d64 0x3ff0000000000000 < a
    · rw [ite_eq_left h']
      rw [lt_iff w1.1 fa, w1.2] at h'
      have k := redK_spec hK fa h' (h.trans (by norm_num))
      rw [acsc_arctan h']
      by_cases hs : (rt a).1 < d64 0x3ff0000000000000
      · rw [ite_eq_left hs] at k ⊢
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sp64_PI2_ok
        rw [arctan_inv' (radR_pos h')]
        exact sp64_out_sub k g1 g2 g3 g4 g5 g6 sp64_pi_ge
      · rw [ite_eq_right hs] at k ⊢
        exact sp64_out_sum k
    · rw [ite_eq_right h']
      rw [lt_iff w1.1 fa, w1.2, not_lt] at h'
      rw [le_antisymm h' h1, inv_one, Real.arcsin_one]
      exact ⟨sp64_PI2h.1, pi2_ulp (by rw [sub_self, abs_zero]; positivity)⟩
  · rw [ite_eq_right h]
    rw [lt_iff fa w27.1, w27.2, not_lt] at h
    have hi := inv_pos.2 h0
    have ht : (val a)⁻¹ ≤ 1 / 2 ^ 27 := by rw [one_div]; exact inv_anti₀ (by positivity) h
    have f : Fin64 (d64 0x3ff0000000000000 / a) := div_fin w1.1 fa h0.ne' (by
      rw [w1.2, one_div, abs_of_pos hi]
      exact ht.trans ((by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 2 ^ (0 : ℤ)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
    refine ⟨f, ?_⟩
    rw [div_val fa f, w1.2, one_div]
    obtain ⟨t1, t2⟩ := arcsin_tiny hi.le ht
    refine faithful_rel ?_
    rw [abs_of_nonneg (hi.le.trans t1), abs_of_nonpos (by linarith only [t1])]
    linarith only [t1, t2]

/-- **`acsc_p0` is faithful**, with no axiom. -/
theorem acscF_spec {W : A64Words} (hK : A64KerOK W) : AcscSpec64 (acscF W) 0 := by
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold acscF
    rw [ite_eq_left ((dom_iff hx).2 h1)]
    have k := acscK_spec hK fa (by rw [va]; exact h1)
    rw [va] at k
    exact odd_shell (g := acscR) acscR_neg hx k.1 (by rw [zpow_zero, one_mul]; exact k.2)
  · unfold acscF acscK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold acscF acscK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold acscF
    rw [ite_eq_right (by rw [dom_iff hx]; exact not_le.2 h1)]; exact sp64_isNaN_nan
  · unfold acscF
    rw [ite_eq_right (lt_nan_right (absW_nan hx))]; exact sp64_isNaN_nan

end Mathri.Special.Acsc.P0
