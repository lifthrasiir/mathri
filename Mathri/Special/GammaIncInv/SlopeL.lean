/-
**Lower bounds of the slopes**: `x·p(x)/Q ≥ x - a` right of `a`, `x·p(x)/P ≥ a·(1 - x/(a + 1))` left of `a + 1`.
-/
module

public import Mathri.Special.GammaIncInv.SlopeR
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.Vanish
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc FloatLib.Numerics Set Filter Topology

/-- `(x - a)·Q ≤ x·p(x)`. -/
theorem Q_le_xdens {a x : ℝ} (ha : 0 < a) (hx : a < x) : (x - a) * igammac a x ≤ x * dens a x := by
  have x0 : 0 < x := ha.trans hx
  have d0 : 0 < x - a := sub_pos.2 hx
  have h := ge_top ha x0 (F := fun t => 1 - t * dens a t / (x - a)) (F' := fun t => -((a - t) * dens a t / (x - a)))
    (fun t ht => ((hasDerivAt_xdens (x0.trans_le ht)).div_const _).const_sub 1) (fun t ht => by
      have t0 := x0.trans_le ht
      have ht' : x ≤ t := ht
      rw [show -((a - t) * dens a t / (x - a)) = (t - a) / (x - a) * dens a t by ring]
      have : 1 ≤ (t - a) / (x - a) := (one_le_div d0).2 (by linarith only [ht'])
      have := mul_le_mul_of_nonneg_right this (dens_pos ha t0).le
      linarith only [this]) (by
      have e : ∀ t : ℝ, 0 < t → a * dens (a + 1) t = t * dens a t := fun t ht => by
        unfold dens
        rw [Real.Gamma_add_one ha.ne', add_sub_cancel_right, show a = (a - 1) + 1 by ring, Real.rpow_add_one ht.ne']
        have := (Real.Gamma_pos_of_pos ha).ne'
        simp only [sub_add_cancel]; field_simp
      have k : Tendsto (fun t => t * dens a t) atTop (𝓝 0) := by
        have := (tendsto_dens (a + 1)).const_mul a
        rw [mul_zero] at this
        exact this.congr' ((eventually_gt_atTop 0).mono fun t ht => e t ht)
      simpa using (k.div_const (x - a)).const_sub 1)
  have k : igammac a x ≤ x * dens a x / (x - a) := by unfold igammac; linarith only [h]
  rw [le_div_iff₀ d0] at k; linarith only [k]

/-- `a·(1 - x/(a + 1))·P ≤ x·p(x)`. -/
theorem P_le_xdens {a x : ℝ} (ha : 0 < a) (x0 : 0 < x) (hx : x < a + 1) : a * (1 - x / (a + 1)) * igamma a x ≤ x * dens a x := by
  have d0 : 0 < a + 1 - x := by linarith only [hx]
  have b0 : 0 < 1 / (a + 1 - x) := by positivity
  have h := le_zero (s := -1) ha x0 (F := fun t => t * dens a t / a * (1 + t * (1 / (a + 1 - x))))
    (F' := fun t => (a - t) * dens a t / a * (1 + t * (1 / (a + 1 - x))) + t * dens a t / a * (1 / (a + 1 - x)))
    (fun t ht => (((hasDerivAt_xdens ht.1).div_const a).mul (((hasDerivAt_id t).mul_const (1 / (a + 1 - x))).const_add 1)).congr_deriv (by simp only [id]; ring)) (fun t ht => by
      have t0 := ht.1
      have h1 := (dens_pos ha t0).le
      have h2 : (a - t) * dens a t / a * (1 + t * (1 / (a + 1 - x))) + t * dens a t / a * (1 / (a + 1 - x)) - dens a t =
          t * dens a t / a * ((a + 1 - t) * (1 / (a + 1 - x)) - 1) := by
        generalize 1 / (a + 1 - x) = β; field_simp; ring
      have h3 : 1 ≤ (a + 1 - t) * (1 / (a + 1 - x)) := by rw [mul_one_div, one_le_div d0]; linarith only [ht.2]
      have := mul_nonneg (div_nonneg (mul_nonneg t0.le h1) ha.le) (sub_nonneg.2 h3)
      linarith only [h2, this]) (by
      have h2 := ((tendsto_xdens_zero ha).div_const a).mul ((((continuous_id.mul_const (1 / (a + 1 - x))).const_add 1).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      rw [zero_div, zero_mul] at h2
      refine h2.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
      simp only [id]
      rw [xdens_eq ht])
  have k : igamma a x ≤ x * dens a x / a * (1 + x * (1 / (a + 1 - x))) := by linarith only [h]
  have e : x * dens a x / a * (1 + x * (1 / (a + 1 - x))) * (a * (1 - x / (a + 1))) = x * dens a x := by field_simp; ring
  have n : 0 ≤ a * (1 - x / (a + 1)) := mul_nonneg ha.le (by rw [sub_nonneg, div_le_one (by linarith only [ha])]; exact hx.le)
  have := mul_le_mul_of_nonneg_right k n
  rw [e] at this; linarith only [this]

theorem slpQ_ge {a x : ℝ} (ha : 0 < a) (hx : a < x) : x - a ≤ |slp true a x| := by
  have P := pqR_pos true ha (ha.trans hx)
  rw [abs_slp true ha (ha.trans hx), le_div_iff₀ P]
  exact Q_le_xdens ha hx

theorem slpQ_ge1 {a x : ℝ} (ha : 0 < a) (a1 : a ≤ 1) (hx : 0 < x) : x ≤ |slp true a x| := by
  have P := pqR_pos true ha hx
  rw [abs_slp true ha hx, le_div_iff₀ P]
  exact mul_le_mul_of_nonneg_left (Q_le_dens1 ha a1 hx) hx.le

theorem slpP_ge {a x : ℝ} (ha : 0 < a) (x0 : 0 < x) (hx : x < a + 1) : a * (1 - x / (a + 1)) ≤ |slp false a x| := by
  have P := pqR_pos false ha x0
  rw [abs_slp false ha x0, le_div_iff₀ P]
  exact P_le_xdens ha x0 hx

end Mathri.Special.GammaIncInv
