/-
`Q(a, x)` for `a` below the program's range: `Q(a, x)/a` hardly depends on `a` (`Q_ratio`), so the program takes `Q` at `a·2^s` and
multiplies it by `2^-s` (`back_near`); `P` is then 1 (`Q_tiny`).
-/
module

public import Mathri.Special.GammaInc.Cmp
public import Mathri.F64.Result
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Special.GammaInc.Top
import Mathri.Special.GammaInc.Low
import Mathri.Special.GammaInc.SmallB
import Mathri.Special.GammaInc.Vanish
import Mathri.Special.GammaInc.ExpReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Filter Topology Set

set_option exponentiation.threshold 2000

/-- `Γ(1 + a) ≥ 1 - 1.6·a`. -/
private theorem Gamma1_ge {a : ℝ} (a0 : 0 < a) : 1 - 8 / 5 * a ≤ Real.Gamma (1 + a) := by
  have s0 : 0 < a + 1 / 2 := by linarith only [a0]
  have h := Real.convexOn_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) (show 1 + a ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith only [a0])
    (by positivity : 0 ≤ a / (a + 1 / 2)) (by positivity : 0 ≤ 1 / 2 / (a + 1 / 2)) (by field_simp)
  simp only [smul_eq_mul] at h
  rw [show a / (a + 1 / 2) * (1 / 2) + 1 / 2 / (a + 1 / 2) * (1 + a) = 1 by field_simp; ring, Real.Gamma_one, Real.Gamma_one_half_eq] at h
  have p : √Real.pi ≤ 17726 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [Real.pi_lt_d4]⟩
  have k := mul_le_mul_of_nonneg_right h s0.le
  rw [show (a / (a + 1 / 2) * √Real.pi + 1 / 2 / (a + 1 / 2) * Real.Gamma (1 + a)) * (a + 1 / 2) = a * √Real.pi + 1 / 2 * Real.Gamma (1 + a) by field_simp] at k
  have m := mul_le_mul_of_nonneg_left p a0.le
  linarith only [k, m, a0]

private theorem dens_a {a t : ℝ} (a0 : 0 < a) (t0 : 0 < t) : dens a t = a * (t ^ a / Real.Gamma (1 + a)) * (Real.exp (-t) / t) := by
  unfold dens
  rw [add_comm, Real.Gamma_add_one a0.ne', Real.rpow_sub_one t0.ne']; field_simp

private theorem log_low {x : ℝ} (hx : 3 / 4 / 2 ^ 1074 ≤ x) : -745 ≤ Real.log x := by
  have h := Real.log_le_log (by positivity) hx
  have k := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow] at h
  norm_num at h k; linarith only [h, k, Real.log_two_lt_d9]

private theorem pow_low {b t : ℝ} (b0 : 0 < b) (t0 : 3 / 4 / 2 ^ 1074 ≤ t) : 1 - 745 * b ≤ t ^ b := by
  have tp : 0 < t := lt_of_lt_of_le (by positivity) t0
  rw [Real.rpow_def_of_pos tp]
  have := Real.add_one_le_exp (Real.log t * b)
  have := mul_le_mul_of_nonneg_right (log_low t0) b0.le
  linarith only [this, ‹_ ≤ Real.exp _›]

/-- `x·p(x) ≤ (x + 1)·Q`. -/
theorem xdens_le_Q {b x : ℝ} (b0 : 0 < b) (_b1 : b ≤ 1) (x0 : 0 < x) : x * dens b x ≤ (x + 1) * igammac b x := by
  have h := le_top b0 x0 (F := fun t => 1 - x / (x + 1) * dens b t) (F' := fun t => -(x / (x + 1) * (((b - 1) / t - 1) * dens b t)))
    (fun t ht => ((hasDerivAt_dens (x0.trans_le ht)).const_mul (x / (x + 1))).const_sub 1) (fun t ht => by
      have t0 := x0.trans_le ht
      have d := (dens_pos b0 t0).le
      have h1 : (1 - b) / t ≤ 1 / x := div_le_div₀ zero_le_one (by linarith only [b0]) x0 ht
      have h2 : x / (x + 1) * (1 + (1 - b) / t) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (add_le_add_right h1 1) (by positivity : 0 ≤ x / (x + 1))
        refine this.trans (le_of_eq ?_); field_simp
      have := mul_le_mul_of_nonneg_right h2 d
      have e : (b - 1) / t = -((1 - b) / t) := by ring
      rw [e]; linarith only [this]) (by simpa using ((tendsto_dens b).const_mul (x / (x + 1))).const_sub 1)
  have k : x / (x + 1) * dens b x ≤ igammac b x := by unfold igammac; linarith only [h]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [x0])] at k
  linarith only [k]

/-- **`Q(a, x)/a` for tiny `a`.** -/
theorem Q_ratio {a b x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 2 ^ 150) (b0 : 0 < b) (b1 : b ≤ 1 / 2 ^ 150) (hx : 3 / 4 / 2 ^ 1074 ≤ x) (x2 : x ≤ 1500) :
    igammac a x * b ≤ (1 + 1 / 2 ^ 130) * (a * igammac b x) := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have n1 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 100000 := by norm_num
  have b1' : b ≤ 1 := by linarith only [b1, n1]
  have ga : 0 < 1 - 8 / 5 * a := by linarith only [a1, n1]
  have gb : 0 < 1 - 745 * b := by linarith only [b1, n1]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / ((1 - 8 / 5 * a) * (1 - 745 * b)) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  -- the densities
  have hd : ∀ t, x ≤ t → dens a t ≤ κ * (a / b) * ((1 + a * t) * dens b t) := by
    intro t ht
    have t0 := x0.trans_le ht
    rw [dens_a a0 t0, dens_a b0 t0]
    have E0 : 0 < Real.exp (-t) / t := by positivity
    have Ga := Real.Gamma_pos_of_pos (by linarith only [a0] : 0 < 1 + a)
    have Gb := Real.Gamma_pos_of_pos (by linarith only [b0] : 0 < 1 + b)
    have u : t ^ a ≤ 1 + a * t := by
      have := rpow_one_add_le_one_add_mul_self (s := t - 1) (by linarith only [t0]) a0.le (by linarith only [a1, n1])
      rw [show 1 + (t - 1) = t by ring] at this
      linarith only [this, a0]
    have u1 : t ^ a / Real.Gamma (1 + a) ≤ (1 + a * t) / (1 - 8 / 5 * a) := div_le_div₀ (by positivity) u ga (Gamma1_ge a0)
    have v1 : 1 - 745 * b ≤ t ^ b / Real.Gamma (1 + b) := by
      rw [le_div_iff₀ Gb]
      have g1 : Real.Gamma (1 + b) ≤ 1 := by rw [add_comm]; exact Gamma_le_one' b0.le b1'
      exact (mul_le_of_le_one_right gb.le g1).trans (pow_low b0 (hx.trans ht))
    have w : (1 + a * t) / (1 - 8 / 5 * a) ≤ κ * (1 + a * t) * (t ^ b / Real.Gamma (1 + b)) := by
      have := mul_le_mul_of_nonneg_left v1 (by positivity : 0 ≤ κ * (1 + a * t))
      refine le_trans (le_of_eq ?_) this
      rw [hκ]; field_simp
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (u1.trans w) a0.le) E0.le
    refine this.trans (le_of_eq ?_)
    field_simp
  -- the comparison
  obtain ⟨R, hR⟩ : ∃ R, R = κ * (a / b) := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  rw [← hR] at hd
  have lim : Tendsto (fun t => 1 - R * ((1 - igamma b t) + a * (b * (1 - igamma b t) + t * dens b t))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => 1 - igamma b t) atTop (𝓝 0) := by simpa using (tendsto_igamma b0).const_sub 1
    have h2 : Tendsto (fun t => t * dens b t) atTop (𝓝 0) := by
      have := (tendsto_rpow_exp b).div_const (Real.Gamma b)
      rw [zero_div] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact (xdens_eq ht).symm
    have h3 := (h1.add (((h1.const_mul b).add h2).const_mul a)).const_mul R
    simpa using h3.const_sub 1
  have h := ge_top a0 x0 (F' := fun t => R * ((1 + a * t) * dens b t)) (fun t ht => by
    have t0 := x0.trans_le ht
    have d1 := (hasDerivAt_igamma_right b0 t0).const_sub 1
    have d2 := hasDerivAt_xdens (a := b) t0
    refine (((d1.add (((d1.const_mul b).add d2).const_mul a)).const_mul R).const_sub 1).congr_deriv ?_
    change -(R * (-dens b t + a * (b * -dens b t + (b - t) * dens b t))) = _
    ring) (fun t ht => hd t ht) lim
  have k := xdens_le_Q b0 b1' x0
  have Q0 := igammac_pos b0 x0.le
  have h' : igammac a x ≤ R * (igammac b x + a * (b * igammac b x + x * dens b x)) := by
    unfold igammac at *; linarith only [h]
  have m : R * (igammac b x + a * (b * igammac b x + x * dens b x)) ≤ R * ((1 + 1502 * a) * igammac b x) := by
    refine mul_le_mul_of_nonneg_left ?_ R0.le
    have j : b * igammac b x + x * dens b x ≤ 1502 * igammac b x := by
      have := mul_le_mul_of_nonneg_right (show b + (x + 1) ≤ 1502 by linarith only [b1', x2]) Q0.le
      linarith only [this, k]
    have := mul_le_mul_of_nonneg_left j a0.le
    linarith only [this]
  have c : κ * (1 + 1502 * a) ≤ 1 + 1 / 2 ^ 130 := by
    rw [hκ, one_div, inv_mul_le_iff₀ (mul_pos ga gb)]
    have q := mul_le_mul (show 1 - 1 / 2 ^ 149 ≤ 1 - 8 / 5 * a by linarith only [a1, (by norm_num : (8 : ℝ) / 5 * (1 / 2 ^ 150) ≤ 1 / 2 ^ 149)])
      (show 1 - 1 / 2 ^ 140 ≤ 1 - 745 * b by linarith only [b1, (by norm_num : (745 : ℝ) * (1 / 2 ^ 150) ≤ 1 / 2 ^ 140)]) (by norm_num) ga.le
    have := mul_le_mul_of_nonneg_right q (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 130)
    have n : 1 + 1502 * (1 / 2 ^ 150 : ℝ) ≤ (1 - 1 / 2 ^ 149) * (1 - 1 / 2 ^ 140) * (1 + 1 / 2 ^ 130) := by norm_num
    linarith only [this, n, a1]
  have f := mul_le_mul_of_nonneg_right (h'.trans m) b0.le
  refine f.trans ?_
  have := mul_le_mul_of_nonneg_right c (mul_pos a0 Q0).le
  refine le_trans (le_of_eq ?_) this
  rw [hR]; field_simp

/-- `P ≈ 1` for tiny `a`. -/
theorem Q_tiny {a x : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (hx : 3 / 4 / 2 ^ 1074 ≤ x) : igammac a x ≤ 746 * a := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  rcases le_total x 1 with h | h
  · have p := igamma_low a0 a1 x0
    have q := pow_low a0 hx
    have X1 : x ^ a ≤ 1 := Real.rpow_le_one x0.le h a0.le
    have X0 : 0 < x ^ a := by positivity
    have m : x * (a / (a + 1)) ≤ a := by
      have : a / (a + 1) ≤ a := div_le_self a0.le (by linarith only [a0])
      exact (mul_le_mul h this (by positivity) zero_le_one).trans (one_mul a).le
    have := mul_le_mul X1 m (by positivity) zero_le_one
    unfold igammac; linarith only [p, q, this]
  · have q := Q_small a0 a1 h
    have L := mul_le_mul_of_nonneg_right a1 (Real.log_nonneg h)
    have := Real.log_le_sub_one_of_pos x0
    have E : Real.exp (-(x - a * Real.log x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [L, this])
    have := mul_le_mul_of_nonneg_left E (by positivity : 0 ≤ 272 / 100 * a)
    linarith only [q, this, a0]

/-- **Back from `a·2^s` to `a`.** -/
theorem back_near {v c : Binary64} {V : ℝ} {s : ℕ} (hs : s ≤ 620) (h2 : 310 ≤ s) (fc : Fin64 c) (vc : val c = 1 / 2 ^ s) (V0 : 0 < V) (V1 : V ≤ 1) (h : Close64 v V 3)
    (hr : 1 / 2 ^ 900 ≤ V → |val v - V| ≤ 81 / 10 / 2 ^ 53 * V) : Close64 (v * c) (V * (1 / 2 ^ s)) 3 := by
  have c0 : (0 : ℝ) < 1 / 2 ^ s := by positivity
  have c1 : (1 : ℝ) / 2 ^ s ≤ 1 / 2 ^ 310 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h2)
  have u1 := ulp_le_of_lt (v := V) (E := 1) V0.ne' (by norm_num) (by rw [abs_of_pos V0]; norm_num; linarith only [V1])
  have u1' : ulp V ≤ 1 / 2 ^ 52 := u1.trans (le_of_eq (by norm_num))
  have hv : Fin64 v ∧ |val v - V| ≤ 8 * ulp V := by
    rcases h with h | h
    · exact ⟨h.1, h.2.trans (le_of_eq (by norm_num))⟩
    · exfalso
      have := h.2
      rw [abs_of_pos V0] at this
      rw [max64_def] at this
      have n : (1 : ℝ) + 2 ^ (3 : ℤ) * (1 / 2 ^ 52) ≤ 2 ^ 1024 - 2 ^ 971 := by norm_num
      linarith only [this, n, V1, u1']
  obtain ⟨fv, h⟩ := hv
  have b : |val v| ≤ 2 := by
    have := abs_le_of_sub h
    rw [abs_of_pos V0] at this
    linarith only [this, V1, u1', (by norm_num : (8 : ℝ) * (1 / 2 ^ 52) ≤ 1)]
  have b2 : |val v * val c| ≤ 2 := by
    rw [vc, abs_mul, abs_of_pos c0]
    exact (mul_le_mul b (c1.trans (by norm_num : (1 : ℝ) / 2 ^ 310 ≤ 1)) c0.le (by norm_num)).trans (by norm_num)
  obtain ⟨f, w⟩ := mul_ok fv fc (b2.trans (by norm_num))
  refine .inl ⟨f, ?_⟩
  rw [w, vc, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  have um := ulp64_ge_min (V * (1 / 2 ^ s))
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 := by
    rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
  rw [e74] at um
  have re := round_err (val v * (1 / 2 ^ s))
  have eu : u = 1 / 2 ^ 53 := by norm_num [u]
  have eη : η = 1 / 2 * (1 / 2 ^ 1074) := by norm_num [η]
  rw [eu, eη] at re
  have T0 : 0 < V * (1 / 2 ^ s) := by positivity
  have yT : |val v * (1 / 2 ^ s) - V * (1 / 2 ^ s)| = |val v - V| * (1 / 2 ^ s) := by rw [← sub_mul, abs_mul, abs_of_pos c0]
  have t := abs_sub_le (Model.roundAt fmt (val v * (1 / 2 ^ s))) (val v * (1 / 2 ^ s)) (V * (1 / 2 ^ s))
  rw [yT] at t
  rcases lt_or_ge V (1 / 2 ^ 900) with hV | hV
  · -- everything is far below the subnormal numbers
    have uV : ulp V ≤ 1 / 2 ^ 952 := (ulp_le_of_lt (v := V) (E := -900) V0.ne' (by norm_num) (by
      rw [abs_of_pos V0, show (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 by norm_num]; exact hV)).trans (by
        rw [show (-900 : ℤ) - 53 = -((953 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div, ← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
    have b3 : |val v| ≤ 1 / 2 ^ 898 := by
      have := abs_le_of_sub h
      rw [abs_of_pos V0] at this
      have n : (1 : ℝ) / 2 ^ 900 + 8 * (1 / 2 ^ 952) ≤ 1 / 2 ^ 898 := by norm_num
      linarith only [this, hV, uV, n]
    have k1 := mul_le_mul b3 c1 c0.le (by positivity)
    have k2 := mul_le_mul (h.trans (mul_le_mul_of_nonneg_left uV (by norm_num))) c1 c0.le (by positivity)
    rw [abs_mul, abs_of_pos c0] at re
    have n1 : (1 : ℝ) / 2 ^ 898 * (1 / 2 ^ 310) ≤ 1 / 2 ^ 1074 := by norm_num
    have n2 : (8 : ℝ) * (1 / 2 ^ 952) * (1 / 2 ^ 310) ≤ 1 / 2 ^ 1074 := by norm_num
    have p : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
    linarith only [t, re, k1, k2, n1, n2, um, p, mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1) (by positivity : 0 ≤ |val v| * (1 / 2 ^ s))]
  have hr := hr hV
  have rv := abs_le.1 hr
  have vp : 0 < val v := by
    have := mul_le_mul_of_nonneg_right (by norm_num : (81 : ℝ) / 10 / 2 ^ 53 ≤ 1 / 2) V0.le
    linarith only [this, rv.1, V0]
  have y0 : 0 < val v * (1 / 2 ^ s) := by positivity
  have sz : (1 : ℝ) / 2 ^ s = 2 ^ (-(s : ℤ)) := by rw [zpow_neg, zpow_natCast, one_div]
  rcases lt_or_ge (val v * (1 / 2 ^ s)) (1 / 2 ^ 1022) with hy | hy
  · -- a subnormal result
    rw [abs_of_pos y0] at re
    have k := mul_le_mul_of_nonneg_right hr c0.le
    have k2 := mul_le_mul_of_nonneg_right rv.1 c0.le
    have n1 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1022) ≤ 1 / 2 ^ 1074 := by norm_num
    have n2 : (81 : ℝ) / 10 / 2 ^ 53 * (V * (1 / 2 ^ s)) ≤ 1 / 100 * (V * (1 / 2 ^ s)) := mul_le_mul_of_nonneg_right (by norm_num) T0.le
    have n3 : (81 : ℝ) / 10 / 2 ^ 53 * (V * (1 / 2 ^ s)) ≤ 81 / 10 / 2 ^ 53 * (102 / 100 * (1 / 2 ^ 1022)) :=
      mul_le_mul_of_nonneg_left (by linarith only [k2, n2, hy, T0]) (by positivity)
    have n4 : (81 : ℝ) / 10 / 2 ^ 53 * (102 / 100 * (1 / 2 ^ 1022)) ≤ 5 * (1 / 2 ^ 1074) := by norm_num
    have n5 := mul_le_mul_of_nonneg_left hy.le (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [t, re, k, n1, n3, n4, n5, um]
  · -- exact
    have ex : Model.roundAt fmt (val v * (1 / 2 ^ s)) = val v * (1 / 2 ^ s) := by
      rw [sz]
      have a1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v| := by
        rw [abs_of_pos vp, show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]]
        exact hy.trans (mul_le_of_le_one_right vp.le (c1.trans (by norm_num)))
      have a2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ (-(s : ℤ))| := by
        rw [← sz, abs_of_pos y0, show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]]
        exact hy
      rw [roundAt_mul_two_zpow _ a1 a2, roundAt_of_onGrid (onGrid_val fv)]
    rw [ex, yT]
    refine (mul_le_mul_of_nonneg_right h c0.le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    -- the unit of `V·2^-s`
    obtain ⟨e, he, e1, e2, -⟩ := ulp_spec (V * (1 / 2 ^ s))
    have e3 : V < 2 ^ (e + 53 + s) := by
      rw [abs_of_pos T0, sz, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at e2
      rwa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    have := ulp_le_of_lt (v := V) (E := e + 53 + s) V0.ne' (by omega) (by rwa [abs_of_pos V0])
    rw [e1, sz]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq ?_)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

end Mathri.Special.GammaInc
