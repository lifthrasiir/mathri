/-
Real facts for the binary64 `lgamma`'s middle path:

* `lg1_bounds`: `|t|/5 ≤ |log Γ(1 + t)| ≤ log 2` for `0 < |t| ≤ 1/2` (convexity of `log Γ`);
* `lg_split_pos`, `lg_split_neg`: `log |Γ(x)| = log Γ(1 + t) ± log |Π|`;
* `log_dd`: `log |P|` from `log |ph|` and `pl/ph` for a double-double close to `P`;
* `mid_comb`: the error of the last additions, within half an ulp of `log |Γ(x)|` when
  `|log |Γ(x)|| ≥ 1/64`.
-/
module

public import Mathri.Lgamma.Spec
public import Mathri.F64.EFT
import Mathri.Lgamma.F64.Convex
import Mathri.Tgamma.F64.NegLog
import Mathri.Tgamma.F64.MidSlots
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem l1 : lgam 1 = 0 := by simp [lgam]
private theorem l2 : lgam 2 = 0 := by simp [lgam]

private theorem l3 : lgam 3 = Real.log 2 := by
  unfold lgam
  have : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; norm_num
  rw [this, abs_of_pos (by norm_num)]

private theorem lhalf : lgam (1 / 2) ≤ Real.log 2 := by
  unfold lgam
  rw [Real.Gamma_one_half_eq, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]
  apply Real.log_le_log (Real.sqrt_pos.2 Real.pi_pos)
  rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_d2; linarith only [this]

private theorem l32 : lgam (3 / 2) ≤ -1 / 10 := by
  unfold lgam
  have e : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hs : Real.sqrt Real.pi ≤ 1775 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_d2; linarith only [this]
  have hp : 0 < Real.sqrt Real.pi / 2 := by positivity
  rw [e, abs_of_pos hp]
  have := Real.log_le_sub_one_of_pos hp
  linarith only [this, hs]

/-- **`|t|/5 ≤ |log Γ(1 + t)| ≤ log 2`** for `0 < |t| ≤ 1/2`. -/
theorem lg1_bounds {t : ℝ} (h0 : t ≠ 0) (h : |t| ≤ 1 / 2) :
    |t| / 5 ≤ |lgam (1 + t)| ∧ |lgam (1 + t)| ≤ Real.log 2 := by
  have hc := lgam_convex_pos
  have hx := abs_le.1 h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have m1 : (1 : ℝ) ∈ Set.Ioi 0 := by simp
  have m2 : (2 : ℝ) ∈ Set.Ioi 0 := by simp only [Set.mem_Ioi]; norm_num
  have m3 : (3 : ℝ) ∈ Set.Ioi 0 := by simp only [Set.mem_Ioi]; norm_num
  have mh : (1 / 2 : ℝ) ∈ Set.Ioi 0 := by simp only [Set.mem_Ioi]; norm_num
  have m32 : (3 / 2 : ℝ) ∈ Set.Ioi 0 := by simp only [Set.mem_Ioi]; norm_num
  have mx : 1 + t ∈ Set.Ioi 0 := by simp only [Set.mem_Ioi]; linarith only [hx.1]
  rcases lt_or_gt_of_ne h0 with hn | hp
  · -- `1/2 ≤ 1 + t < 1`: `0 ≤ log Γ ≤ log √π`
    rw [abs_of_neg hn]
    have lo : 0 ≤ lgam (1 + t) := by
      have := lgam_ge_left hc mx m2 (a := 1) (by linarith only [hn]) (by norm_num) (by rw [l1, l2])
      rw [l1] at this; exact this
    have up : lgam (1 + t) ≤ Real.log 2 := by
      have := lgam_le_seg hc mh m1 (x := 1 + t) (by linarith only [hx.1]) (by linarith only [hn])
      rw [l1] at this
      exact this.trans (max_le lhalf hl2.le)
    rw [abs_of_nonneg lo]
    refine ⟨?_, up⟩
    -- `1 = λ(1 + t) + (1 - λ)(3/2)`, `λ = 1/(1 - 2t)`
    have hd : 0 < 1 - 2 * t := by linarith only [hn]
    have key := hc.2 mx m32 (show (0 : ℝ) ≤ 1 / (1 - 2 * t) by positivity)
      (show (0 : ℝ) ≤ -2 * t / (1 - 2 * t) by
        apply div_nonneg (by linarith only [hn]) hd.le) (by field_simp; ring)
    have e : (1 / (1 - 2 * t)) • (1 + t) + (-2 * t / (1 - 2 * t)) • (3 / 2 : ℝ) = 1 := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e, l1] at key
    simp only [smul_eq_mul] at key
    have k2 : 0 ≤ lgam (1 + t) + -2 * t * lgam (3 / 2) := by
      have := mul_le_mul_of_nonneg_left key hd.le
      rw [mul_zero] at this
      have e2 : (1 - 2 * t) * (1 / (1 - 2 * t) * lgam (1 + t) + -2 * t / (1 - 2 * t) * lgam (3 / 2)) =
          lgam (1 + t) + -2 * t * lgam (3 / 2) := by field_simp
      linarith only [this, e2]
    have k3 : -2 * t * lgam (3 / 2) ≤ -2 * t * (-1 / 10) :=
      mul_le_mul_of_nonneg_left l32 (by linarith only [hn])
    linarith only [k2, k3]
  · -- `1 < 1 + t ≤ 3/2`: `-log 2 ≤ log Γ ≤ 2t·log Γ(3/2)`
    rw [abs_of_pos hp]
    have up : lgam (1 + t) ≤ -t / 5 := by
      have key := hc.2 m1 m32 (show (0 : ℝ) ≤ 1 - 2 * t by linarith only [hx.2])
        (show (0 : ℝ) ≤ 2 * t by linarith only [hp]) (by ring)
      have e : (1 - 2 * t) • (1 : ℝ) + (2 * t) • (3 / 2 : ℝ) = 1 + t := by
        simp only [smul_eq_mul]; ring
      rw [e, l1] at key
      simp only [smul_eq_mul, mul_zero, zero_add] at key
      have k3 : 2 * t * lgam (3 / 2) ≤ 2 * t * (-1 / 10) :=
        mul_le_mul_of_nonneg_left l32 (by linarith only [hp])
      linarith only [key, k3]
    have lo : -Real.log 2 ≤ lgam (1 + t) := by
      -- `2 = λ(1 + t) + (1 - λ)·3`, `λ = 1/(2 - t)`
      have hd : 0 < 2 - t := by linarith only [hx.2]
      have key := hc.2 mx m3 (show (0 : ℝ) ≤ 1 / (2 - t) by positivity)
        (show (0 : ℝ) ≤ (1 - t) / (2 - t) by apply div_nonneg (by linarith only [hx.2]) hd.le)
        (by field_simp; ring)
      have e : (1 / (2 - t)) • (1 + t) + ((1 - t) / (2 - t)) • (3 : ℝ) = 2 := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, l2, l3] at key
      simp only [smul_eq_mul] at key
      have k2 : 0 ≤ lgam (1 + t) + (1 - t) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left key hd.le
        rw [mul_zero] at this
        have e2 : (2 - t) * (1 / (2 - t) * lgam (1 + t) + (1 - t) / (2 - t) * Real.log 2) =
            lgam (1 + t) + (1 - t) * Real.log 2 := by field_simp
        linarith only [this, e2]
      have k3 : (1 - t) * Real.log 2 ≤ Real.log 2 := by
        have := mul_le_mul_of_nonneg_right (show 1 - t ≤ 1 by linarith only [hp]) hl2.le
        linarith only [this]
      linarith only [k2, k3]
    rw [abs_of_nonpos (by linarith only [up, hp])]
    constructor <;> linarith only [up, lo]

/-- `log |Γ(x)| = log Γ(1 + t) + log Π` for `n ≥ 1`. -/
theorem lg_split_pos {X : ℝ} {n : ℤ} (hn : |X - n| ≤ 1 / 2) {P : ℝ} (hP : 0 < P)
    (hg : Real.Gamma X = Real.Gamma (1 + (X - n)) * P) :
    lgam X = Real.log (Real.Gamma (1 + (X - n))) + Real.log |P| := by
  have hG : 0 < Real.Gamma (1 + (X - n)) :=
    Real.Gamma_pos_of_pos (by linarith only [(abs_le.1 hn).1])
  unfold lgam
  rw [hg, abs_mul, abs_of_pos hG, Real.log_mul hG.ne' (abs_pos.2 hP.ne').ne']

/-- `log |Γ(x)| = log Γ(1 + t) - log |Π|` for `n ≤ 0`. -/
theorem lg_split_neg {X : ℝ} {n : ℤ} (hn : |X - n| ≤ 1 / 2) {P : ℝ} (hP : P ≠ 0)
    (hg : Real.Gamma (1 + (X - n)) = Real.Gamma X * P) :
    lgam X = Real.log (Real.Gamma (1 + (X - n))) - Real.log |P| := by
  have hG : 0 < Real.Gamma (1 + (X - n)) :=
    Real.Gamma_pos_of_pos (by linarith only [(abs_le.1 hn).1])
  have hX : Real.Gamma X ≠ 0 := by
    intro h; rw [h, zero_mul] at hg; linarith only [hg, hG]
  have hpos : 0 < Real.Gamma X * P := hg ▸ hG
  have e : Real.log (Real.Gamma X * P) = Real.log |Real.Gamma X| + Real.log |P| := by
    rw [← abs_of_pos hpos, abs_mul, Real.log_mul (abs_ne_zero.2 hX) (abs_ne_zero.2 hP)]
  unfold lgam
  rw [hg, e]
  ring

/-- **`log |P|` from a double-double**: `|ph + pl - P| ≤ 2^-88·|P|`, `|pl| ≤ 2^-46·|ph|` give
`log |P|` within `2^-86` of `log |ph| + pl/ph`. -/
theorem log_dd {ph pl P : ℝ} (hP : P ≠ 0) (hph : ph ≠ 0) (he : |ph + pl - P| ≤ 1 / 2 ^ 88 * |P|)
    (hpl : |pl| ≤ 1 / 2 ^ 46 * |ph|) (hh : |P| ≤ 2 * |ph|) :
    |Real.log |P| - Real.log |ph| - pl / ph| ≤ 1 / 2 ^ 86 := by
  have hph0 : 0 < |ph| := abs_pos.2 hph
  set r := pl / ph with hr
  set d := (P - ph - pl) / ph with hd
  have hr' : |r| ≤ 1 / 2 ^ 46 := by
    rw [hr, abs_div, div_le_iff₀ hph0]; exact hpl
  have hd' : |d| ≤ 1 / 2 ^ 87 := by
    rw [hd, abs_div, div_le_iff₀ hph0]
    rw [show P - ph - pl = -(ph + pl - P) by ring, abs_neg]
    have := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 1 / 2 ^ 88 by norm_num)
    linarith only [he, this]
  have eP : P / ph = 1 + (r + d) := by rw [hr, hd]; field_simp; ring
  have hδ : |r + d| ≤ 1 / 2 := (abs_add_le _ _).trans (by linarith only [hr', hd'])
  have hpos : 0 < 1 + (r + d) := by linarith only [(abs_le.1 hδ).1]
  have el : Real.log |P| - Real.log |ph| = Real.log (1 + (r + d)) := by
    rw [← Real.log_div (abs_ne_zero.2 hP) (abs_ne_zero.2 hph), ← abs_div, eP, abs_of_pos hpos]
  rw [el]
  have hn := Mathri.Tgamma.log1p_near hδ
  have hsq : (r + d) ^ 2 ≤ 1 / 2 ^ 90 := by
    have h1 : |r + d| ≤ 1 / 2 ^ 45 := (abs_add_le _ _).trans (by linarith only [hr', hd'])
    have h2 := mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
    rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg _)] at h2
    linarith only [h2]
  have : Real.log (1 + (r + d)) - r = (Real.log (1 + (r + d)) - (r + d)) + d := by ring
  rw [this]
  have := abs_add_le (Real.log (1 + (r + d)) - (r + d)) d
  linarith only [this, hn, hsq, hd']

private theorem abs7 (a b c d e f g : ℝ) :
    |a + b + c + d - e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  have h1 := abs_add_le (a + b + c + d - e + f) g
  have h2 := abs_add_le (a + b + c + d - e) f
  have h3 := abs_sub (a + b + c + d) e
  have h4 := abs_add_le (a + b + c) d
  have h5 := abs_add_le (a + b) c
  have h6 := abs_add_le a b
  linarith only [h1, h2, h3, h4, h5, h6]

/-- **The last additions** of the middle path: `S1 + U` within half an ulp of
`f = G + σ·Λ`, `|f| ≥ 1/64`, from the errors of every step (`σ = ±1`). -/
theorem mid_comb {f G Λ Λ' r g12 gh gl lh ll q w T U S1 S2 : ℝ} (σ : ℝ) (hσ : |σ| = 1)
    (hf : f = G + σ * Λ) (hΛ : |Λ - Λ' - r| ≤ 1 / 2 ^ 86) (hr : |r| ≤ 1 / 2 ^ 46)
    (hg : |g12 - G| ≤ 1 / 2 ^ 60) (hG : |G| ≤ 6932 / 10000)
    (hgs : gh + gl = g12) (hgl : |gl| ≤ u * |g12| + η)
    (hl : |lh + ll - Λ'| ≤ |Λ'| / 2 ^ 61) (hll : |ll| ≤ |Λ'| / 2 ^ 10) (hlh : |lh| ≤ 2 * |Λ'|)
    (hq : |q - r| ≤ u * |r| + η) (hw : |w - (ll + q)| ≤ u * |ll + q| + η)
    (hS : S1 + S2 = σ * lh + gh) (hS2 : |S2| ≤ u * |σ * lh + gh| + η)
    (hT : |T - (gl + σ * w)| ≤ u * |gl + σ * w| + η) (hU : |U - (S2 + T)| ≤ u * |S2 + T| + η)
    (hlow : 1 / 64 ≤ |f|) : |S1 + U - f| ≤ ulp f / 2 := by
  have hu : u = 1 / 2 ^ 53 := by show (2 : ℝ) ^ (-53 : ℤ) = _; norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by show (2 : ℝ) ^ (-1075 : ℤ) ≤ _; norm_num
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  rw [hu] at hgl hq hw hS2 hT hU
  have sm : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσ, one_mul]
  have a1 : |q| ≤ |q - r| + |r| := by
    have := abs_add_le (q - r) r; rwa [sub_add_cancel] at this
  have a2 := abs_add_le ll q
  have a3 : |w| ≤ |w - (ll + q)| + |ll + q| := by
    have := abs_add_le (w - (ll + q)) (ll + q); rwa [sub_add_cancel] at this
  have a4 : |g12| ≤ |g12 - G| + |G| := by
    have := abs_add_le (g12 - G) G; rwa [sub_add_cancel] at this
  have a5 : |gh| ≤ |g12| + |gl| := by
    have := abs_sub g12 gl; rwa [show g12 - gl = gh by linarith only [hgs]] at this
  have a6 : |σ * lh + gh| ≤ |lh| + |gh| := by
    have := abs_add_le (σ * lh) gh; rwa [sm] at this
  have a7 : |gl + σ * w| ≤ |gl| + |w| := by
    have := abs_add_le gl (σ * w); rwa [sm] at this
  have a8 : |T| ≤ |T - (gl + σ * w)| + |gl + σ * w| := by
    have := abs_add_le (T - (gl + σ * w)) (gl + σ * w); rwa [sub_add_cancel] at this
  have a9 := abs_add_le S2 T
  have eD : S1 + U - f = (g12 - G) + σ * (lh + ll - Λ') + σ * (q - r) + σ * (w - (ll + q)) -
      σ * (Λ - Λ' - r) + (T - (gl + σ * w)) + (U - (S2 + T)) := by
    linear_combination hS - hf + hgs
  have hD := abs7 (g12 - G) (σ * (lh + ll - Λ')) (σ * (q - r)) (σ * (w - (ll + q)))
    (σ * (Λ - Λ' - r)) (T - (gl + σ * w)) (U - (S2 + T))
  rw [← eD, sm, sm, sm, sm] at hD
  set L := |Λ'|
  have hL0 : 0 ≤ L := abs_nonneg _
  have hB : |S1 + U - f| ≤ 1 / 2 ^ 60 + L * (8 / 2 ^ 63) + 1 / 2 ^ 80 := by
    linarith only [hD, hg, hl, hq, hw, hΛ, hT, hU, hr, hll, hlh, hgl, hS2, hG, hη, hη0, hL0,
      a1, a2, a3, a4, a5, a6, a7, a8, a9, abs_nonneg q, abs_nonneg (ll + q), abs_nonneg w,
      abs_nonneg g12, abs_nonneg gl, abs_nonneg S2, abs_nonneg T, abs_nonneg (gl + σ * w),
      abs_nonneg (σ * lh + gh), abs_nonneg (S2 + T), abs_nonneg r]
  -- `|Λ'| ≤ |f| + |G| + 2^-45`
  have hLf : L ≤ |f| + 6932 / 10000 + 1 / 2 ^ 45 := by
    have b1 : |Λ| = |f - G| := by rw [hf, add_sub_cancel_left, sm]
    have b2 := abs_sub f G
    have b3 : L ≤ |Λ| + |Λ - Λ' - r| + |r| := by
      have := abs_sub (Λ - (Λ - Λ' - r)) r
      rw [show Λ - (Λ - Λ' - r) - r = Λ' by ring] at this
      have := abs_sub Λ (Λ - Λ' - r)
      linarith
    linarith only [b1, b2, b3, hG, hΛ, hr]
  rcases le_or_gt |f| (1 / 4) with hs | hb
  · have hU2 : (2 : ℝ) ^ ((-6 : ℤ) - 52) ≤ ulp f :=
      ulp_ge_pow (by rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; exact hlow)
    rw [show (2 : ℝ) ^ ((-6 : ℤ) - 52) = 1 / 2 ^ 58 by norm_num] at hU2
    have : L * (8 / 2 ^ 63) ≤ (1 / 4 + 6932 / 10000 + 1 / 2 ^ 45) * (8 / 2 ^ 63) :=
      mul_le_mul_of_nonneg_right (by linarith only [hLf, hs]) (by norm_num)
    linarith only [hB, hU2, this]
  · have hU2 := ulp_ge f
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU2
    have : L * (8 / 2 ^ 63) ≤ (|f| + 6932 / 10000 + 1 / 2 ^ 45) * (8 / 2 ^ 63) :=
      mul_le_mul_of_nonneg_right hLf (by norm_num)
    linarith only [hB, hU2, this, hb]

end Mathri.Lgamma
