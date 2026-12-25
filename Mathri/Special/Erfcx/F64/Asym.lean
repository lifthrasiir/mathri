/-
The binary64 `erfcx` from `26` on, in round-to-nearest: the kernel of `Mathri.Special.Erfcx.F32.Asym` on a
binary64 `x` with `x·x` rounded, up to `2^30` (`asym64_spec`), and `C/x` from there on
(`far64_spec`), where `√π·x·erfcx x` is within `2^-61` of 1 and the result may be subnormal.
-/
module

public import Mathri.Special.Erfcx.F64.Fn
import Mathri.Special.Erfcx.F64.Rel
import Mathri.Erf.F32.Poly
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Erf (dq forall₂_dq hornerR_eq_pv)

set_option exponentiation.threshold 2000

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]

private theorem isp_bounds : 0 < √Real.pi ∧ 1 / 2 ≤ 1 / √Real.pi ∧ 1 / √Real.pi ≤ 1 := by
  have hpi0 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi2 : √Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [Real.pi_le_four]
  refine ⟨hpi0, one_div_le_one_div_of_le hpi0 hpi2, ?_⟩
  rw [div_le_one hpi0, Real.one_le_sqrt]; linarith only [Real.pi_gt_three]

private theorem isp_rel : |val (f64w wISP) - 1 / √Real.pi| ≤ 1 / 2 ^ 54 * (1 / √Real.pi) := by
  linarith only [isp_spec.2, isp_bounds.2.1]

/-- `32/(x·x)`, with the square rounded. -/
private theorem v_spec {x : Binary64} (fx : Fin64 x) (h1 : 26 ≤ val x) (h2 : val x ≤ 2 ^ 30) :
    let v := div64M .nearest (f64w w32) (mul64M .nearest x x)
    Fin64 v ∧ |val v - 32 / val x ^ 2| ≤ 1 / 2 ^ 54 ∧ 0 < 32 / val x ^ 2 ∧
      32 / val x ^ 2 ≤ 48 / 1000 := by
  intro v
  set a := val x with ha
  have ha0 : 0 < a := by linarith only [h1]
  have hs1 : 676 ≤ a ^ 2 := by nlinarith only [h1]
  have hs2 : a ^ 2 ≤ 2 ^ 60 := by
    have := pow_le_pow_left₀ ha0.le h2 2; exact this.trans (by norm_num)
  have hsp : 0 < a ^ 2 := by positivity
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  obtain ⟨sf, se⟩ := mulN fx fx (by
    rw [← ha, ← pow_two, abs_of_pos hsp]
    exact le_trans (hs2.trans (by norm_num)) big_le_posMax)
  rw [← ha, ← pow_two, abs_of_pos hsp, hu] at se
  set s := ExecFloat.Binary.mul x x .nearest
  have se' : |val s - a ^ 2| ≤ 1 / 2 ^ 52 * a ^ 2 := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 53 * 676 := by norm_num
    linarith only [se, hη, hs1, this]
  obtain ⟨p1, p2⟩ := abs_le.1 se'
  have hs3 : 675 ≤ val s := by
    have := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 52)
    norm_num at this p1 ⊢; linarith only [this, p1]
  have hs0 : 0 < val s := by linarith only [hs3]
  obtain ⟨cf, cv⟩ := c32_spec
  have hq : 32 / val s ≤ 48 / 1000 := by
    rw [div_le_iff₀ hs0]; linarith only [hs3]
  have hq0 : 0 < 32 / val s := by positivity
  have hr1 : 32 / a ^ 2 ≤ 48 / 1000 := by
    rw [div_le_iff₀ hsp]; linarith only [hs1]
  have hr0 : 0 < 32 / a ^ 2 := by positivity
  obtain ⟨vf, ve⟩ := divN cf sf hs0.ne' (by
    rw [cv, abs_of_pos hq0, h1023]; exact hq.trans (by norm_num))
  rw [cv, abs_of_pos hq0, hu] at ve
  have hd : |32 / val s - 32 / a ^ 2| ≤ 1 / 2 ^ 52 * (48 / 1000) := by
    have e : 32 / val s - 32 / a ^ 2 = -(val s - a ^ 2) / a ^ 2 * (32 / val s) := by
      field_simp; ring
    rw [e, abs_mul, abs_div, abs_neg, abs_of_pos hsp, abs_of_pos hq0]
    refine mul_le_mul ?_ hq hq0.le (by positivity)
    rw [div_le_iff₀ hsp]; exact se'
  refine ⟨vf, ?_, hr0, hr1⟩
  have h3 := abs_sub_le (val v) (32 / val s) (32 / a ^ 2)
  have h4 : (1 : ℝ) / 2 ^ 53 * (48 / 1000) + 1 / 2 ^ 200 + 1 / 2 ^ 52 * (48 / 1000) ≤ 1 / 2 ^ 54 := by
    norm_num
  linarith only [h3, h4, hd, ve, hη, hq]

/-- **`26 ≤ x ≤ 2^30`.** -/
theorem asym64_spec {x : Binary64} (fx : Fin64 x) (h1 : 26 ≤ val x) (h2 : val x ≤ 2 ^ 30) :
    Fin64 (asymM .nearest x) ∧
      |val (asymM .nearest x) - erfcx (val x)| ≤ 1 / 2 ^ 50 * erfcx (val x) := by
  obtain ⟨vf, ve, hv0, hv1⟩ := v_spec fx h1 h2
  unfold asymM
  set v := div64M .nearest (f64w w32) (mul64M .nearest x x)
  set a := val x with ha
  have ha0 : 0 < a := by linarith only [h1]
  set r := 32 / a ^ 2 with hr
  have hvR : |val v| ≤ ((1 / 20 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val v) r
    rw [abs_of_pos hv0] at this
    push_cast
    linarith only [this, ve, hv1, show (1 : ℝ) / 2 ^ 54 ≤ 1 / 1000 by norm_num]
  have hrR : |r| ≤ ((1 / 20 : ℚ) : ℝ) := by
    rw [abs_of_pos hv0]; push_cast; linarith only [hv1]
  -- S
  obtain ⟨Sf, Se⟩ := Erf.hornerM_HornerErr .nearest (R := 1 / 20) (by norm_num) (by norm_num) vf hvR
    (forall₂_dq asymQ_fin) (by decide +kernel) (by decide)
  rw [hornerR_eq_pv] at Se
  have hSb := (Rat.cast_le (K := ℝ)).2
    (show hornerE (1 / 20) (asymQ.map dq) ≤ 11 / 10 / 2 ^ 52 by decide +kernel)
  have hL := abs_pv_sub_le (R := 1 / 20) hvR hrR (asymQ.map dq)
  have hLb := (Rat.cast_le (K := ℝ)).2
    (show pvL (1 / 20) (asymQ.map dq) ≤ 1 / 50 by decide +kernel)
  have hL0 : (0 : ℝ) ≤ (pvL (1 / 20) (asymQ.map dq) : ℚ) := by
    exact_mod_cast (show (0 : ℚ) ≤ pvL (1 / 20) (asymQ.map dq) by decide +kernel)
  have hser := asym_series ha0 (by rw [← hr]; linarith only [hv1])
  rw [← hr] at hser
  push_cast at hSb hLb
  set G := √Real.pi * a * erfcx a with hG
  have hSG : |val (hornerM .nearest v asymQ) - G| ≤ 6 / 5 / 2 ^ 52 := by
    have t1 := abs_sub_le (val (hornerM .nearest v asymQ)) (pv (asymQ.map dq) (val v)) G
    have t2 := abs_sub_le (pv (asymQ.map dq) (val v)) (pv (asymQ.map dq) r) G
    have t3 := mul_le_mul ve hLb hL0 (by positivity)
    have t4 : 11 / 10 / 2 ^ 52 + 1 / 2 ^ 54 * (1 / 50) + 1 / 2 ^ 56 ≤ (6 / 5 / 2 ^ 52 : ℝ) := by
      norm_num
    linarith only [t1, t2, t3, t4, Se, hSb, hL, hser]
  -- G
  have hP1 : |pv (asymQ.map dq) r - 1| ≤ 1 / 1000 := by
    have h := abs_pv_sub_le (R := 1 / 20) (a := r) (b := 0) hrR
      (by rw [abs_zero]; push_cast; norm_num) (asymQ.map dq)
    have e0 : pv (asymQ.map dq) 0 = 1 := by
      have : (asymQ.map dq).headD 0 = 1 := by decide +kernel
      obtain ⟨c, l, hc⟩ : ∃ c l, asymQ.map dq = c :: l := ⟨_, _, rfl⟩
      rw [hc] at this ⊢
      simp only [List.headD_cons] at this
      simp [this]
    rw [e0, sub_zero, abs_of_pos hv0] at h
    exact h.trans ((mul_le_mul hv1 hLb hL0 (by norm_num)).trans (by norm_num))
  obtain ⟨g1, g2⟩ := abs_le.1 hser
  obtain ⟨g3, g4⟩ := abs_le.1 hP1
  norm_num at g1 g2
  have hG1 : 99 / 100 ≤ G := by linarith only [g2, g3]
  have hG2 : G ≤ 101 / 100 := by linarith only [g1, g4]
  have hG0 : 0 < G := by linarith only [hG1]
  have hSrel : |val (hornerM .nearest v asymQ) - G| ≤ 5 / 4 / 2 ^ 52 * G := by
    refine hSG.trans ?_
    have := mul_le_mul_of_nonneg_left hG1 (by positivity : (0 : ℝ) ≤ 5 / 4 / 2 ^ 52)
    exact le_trans (by norm_num) this
  -- t
  obtain ⟨hpi0, hI, hI1⟩ := isp_bounds
  have pf := isp_spec.1
  have pe := isp_rel
  set I := 1 / √Real.pi with hId
  obtain ⟨p1, p2⟩ := abs_le.1 pe
  have hC0 : 0 < val (f64w wISP) := by norm_num at p1; linarith only [p1, hI]
  have hC1 : val (f64w wISP) ≤ 2 := by norm_num at p2; linarith only [p2, hI1]
  have hCa : 0 < val (f64w wISP) / a := div_pos hC0 ha0
  have hCa1 : val (f64w wISP) / a ≤ 1 := by
    rw [div_le_one ha0]; linarith only [hC1, h1]
  obtain ⟨tf, te⟩ := divN pf fx (by rw [← ha]; exact ha0.ne') (by
    rw [← ha, abs_of_pos hCa, h1023]; exact hCa1.trans (by norm_num))
  rw [← ha, abs_of_pos hCa, hu] at te
  set t := ExecFloat.Binary.div (f64w wISP) x .nearest
  have hT0 : 0 < I / a := div_pos (by linarith only [hI]) ha0
  have hTlo : 1 / 2 ^ 31 ≤ I / a := by
    calc (1 : ℝ) / 2 ^ 31 = 1 / 2 / 2 ^ 30 := by norm_num
      _ ≤ _ := div_le_div₀ (by linarith only [hI]) hI ha0 h2
  have hCT : |val (f64w wISP) / a - I / a| ≤ 1 / 2 ^ 54 * (I / a) := by
    rw [← sub_div, abs_div, abs_of_pos ha0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right pe ha0.le
  have htT : |val t - I / a| ≤ 1 / 2 ^ 52 * (I / a) := by
    have h3 := abs_sub_le (val t) (val (f64w wISP) / a) (I / a)
    have h4 := (abs_le.1 hCT).2
    have hη : η ≤ 1 / 2 ^ 200 := η_le
    have h5 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 31) := by norm_num
    norm_num at te hCT h4 hTlo h5 hη ⊢
    linarith only [h3, h4, h5, hη, te, hCT, hT0, hTlo]
  -- y
  have hTG : 1 / 2 ^ 1000 ≤ I / a * G := by
    have := mul_le_mul hTlo hG1 (by norm_num) hT0.le
    exact le_trans (by norm_num) this
  have hpn := prod_near hT0 hG0 (by positivity) (by positivity) (by norm_num) (by norm_num) htT hSrel
  have hT1 : I / a ≤ 1 := by rw [div_le_one ha0]; linarith only [hI1, h1]
  obtain ⟨yf, ye⟩ := mulN tf Sf (by
    have h3 := abs_sub_abs_le_abs_sub (val t * val (hornerM .nearest v asymQ)) (I / a * G)
    rw [abs_of_pos (mul_pos hT0 hG0)] at h3
    have h4 : I / a * G ≤ 1 * 2 := mul_le_mul hT1 (by linarith only [hG2]) hG0.le (by norm_num)
    have h5 : (1 / 2 ^ 52 + 5 / 4 / 2 ^ 52 + 1 / 2 ^ 98) * (I / a * G) ≤ 1 * (1 * 2) :=
      mul_le_mul (by norm_num) h4 (mul_pos hT0 hG0).le (by norm_num)
    exact le_trans (by linarith only [h3, h4, h5, hpn])
      (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (1023 : ℤ)) big_le_posMax))
  have hy := mul_rel hT0 hG0 (by positivity) (by positivity) (by norm_num) (by norm_num) htT hSrel
    ye hTG
  have e : I / a * G = erfcx a := by
    rw [hId, hG]; field_simp
  rw [e] at hy
  exact ⟨yf, hy.trans (mul_le_mul_of_nonneg_right (by norm_num) (erfcx_pos _).le)⟩

/-- `2^30 ≤ x`: a relative error, and the half spacing of a subnormal result. -/
private theorem far64_err {x : Binary64} (fx : Fin64 x) (h : 2 ^ 30 ≤ val x) :
    Fin64 (div64M .nearest (f64w wISP) x) ∧
      |val (div64M .nearest (f64w wISP) x) - erfcx (val x)| ≤ 1 / 2 ^ 51 * erfcx (val x) + η := by
  obtain ⟨hpi0, hI, hI1⟩ := isp_bounds
  have pf := isp_spec.1
  have pe := isp_rel
  set a := val x with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) h
  set I := 1 / √Real.pi with hId
  obtain ⟨p1, p2⟩ := abs_le.1 pe
  have hC0 : 0 < val (f64w wISP) := by norm_num at p1; linarith only [p1, hI]
  have hC1 : val (f64w wISP) ≤ 2 := by norm_num at p2; linarith only [p2, hI1]
  have hCa : 0 < val (f64w wISP) / a := div_pos hC0 ha0
  have hCa1 : val (f64w wISP) / a ≤ 1 := by
    rw [div_le_one ha0]; linarith only [hC1, h, show (2 : ℝ) ≤ 2 ^ 30 by norm_num]
  obtain ⟨tf, te⟩ := divN pf fx (by rw [← ha]; exact ha0.ne') (by
    rw [← ha, abs_of_pos hCa, h1023]; exact hCa1.trans (by norm_num))
  rw [← ha, abs_of_pos hCa, hu] at te
  refine ⟨tf, ?_⟩
  set t := ExecFloat.Binary.div (f64w wISP) x .nearest
  have hT0 : 0 < I / a := div_pos (by linarith only [hI]) ha0
  have hCT : |val (f64w wISP) / a - I / a| ≤ 1 / 2 ^ 54 * (I / a) := by
    rw [← sub_div, abs_div, abs_of_pos ha0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right pe ha0.le
  -- G
  have s1 := sum_erfcxTerm_le ha0 1
  have s2 := le_sum_erfcxTerm ha0 0
  have e1 : ∑ k ∈ Finset.range (2 * 1), erfcxTerm a k = 1 - 1 / 2 / a ^ 2 := by
    simp [Finset.sum_range_succ, erfcxTerm]; ring
  have e2 : ∑ k ∈ Finset.range (2 * 0 + 1), erfcxTerm a k = 1 := by
    simp [erfcxTerm]
  rw [e1] at s1
  rw [e2] at s2
  have ha2 : 1 / 2 / a ^ 2 ≤ 1 / 2 ^ 61 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    calc 1 / 2 / a ^ 2 ≤ 1 / 2 / (2 ^ 30) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) this
      _ ≤ _ := by norm_num
  have e : I / a * (√Real.pi * a * erfcx a) = erfcx a := by rw [hId]; field_simp
  have k1 := mul_le_mul_of_nonneg_left s2 hT0.le
  have k2 := mul_le_mul_of_nonneg_left (show 1 - 1 / 2 ^ 61 ≤ √Real.pi * a * erfcx a by
    linarith only [s1, ha2]) hT0.le
  rw [e] at k1 k2
  have hGT : |I / a - erfcx a| ≤ 1 / 2 ^ 61 * (I / a) := by
    rw [abs_le]; norm_num at k2 ⊢; constructor <;> linarith only [k1, k2, hT0]
  have hF := erfcx_pos a
  have hTF : I / a ≤ 2 * erfcx a := by norm_num at k2; linarith only [k2, hT0]
  have hq := (abs_le.1 hCT).2
  have t1 := abs_sub_le (val t) (val (f64w wISP) / a) (erfcx a)
  have t2 := abs_sub_le (val (f64w wISP) / a) (I / a) (erfcx a)
  generalize η = z at *
  norm_num at te hCT hq hGT k2 ⊢
  linarith only [te, hCT, hq, hGT, hTF, t1, t2, hF, k2, hT0]

/-- **`2^30 ≤ x`.** -/
theorem far64_spec {x : Binary64} (fx : Fin64 x) (h : 2 ^ 30 ≤ val x) :
    Fin64 (div64M .nearest (f64w wISP) x) ∧
      |val (div64M .nearest (f64w wISP) x) - erfcx (val x)| ≤ 2 ^ (3 : ℤ) * ulp (erfcx (val x)) := by
  obtain ⟨f, e⟩ := far64_err fx h
  refine ⟨f, e.trans ?_⟩
  have hF := erfcx_pos (val x)
  have u1 := ulp_ge (erfcx (val x))
  rw [abs_of_pos hF, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u1
  have u2 := ulp64_ge_min (erfcx (val x))
  have hη : 2 * η = 2 ^ (-1074 : ℤ) := by
    rw [show η = 2 ^ (-1075 : ℤ) from rfl, show (-1074 : ℤ) = -1075 + 1 by norm_num,
      zpow_add₀ (by norm_num)]; ring
  rw [← hη] at u2
  have hη0 : 0 ≤ η := by positivity
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  generalize η = z at *
  norm_num at u1 ⊢
  linarith only [u1, u2, hη0]

/-- `erfcx` from below, from `1` on. -/
theorem erfcx_ge_inv {a : ℝ} (h : 1 ≤ a) : (1 - 1 / 2 / a ^ 2) * (1 / √Real.pi / a) ≤ erfcx a := by
  have ha0 : 0 < a := by linarith only [h]
  have hpi0 := isp_bounds.1
  have s1 := sum_erfcxTerm_le ha0 1
  have e1 : ∑ k ∈ Finset.range (2 * 1), erfcxTerm a k = 1 - 1 / 2 / a ^ 2 := by
    simp [Finset.sum_range_succ, erfcxTerm]; ring
  rw [e1] at s1
  have := mul_le_mul_of_nonneg_right s1 (by positivity : 0 ≤ 1 / √Real.pi / a)
  refine this.trans (le_of_eq ?_)
  field_simp

/-- `erfcx a ≥ 1/(8a)` from `1` on. -/
theorem erfcx_ge_inv8 {a : ℝ} (h : 1 ≤ a) : 1 / 8 / a ≤ erfcx a := by
  have ha0 : 0 < a := by linarith only [h]
  have hI := isp_bounds.2.1
  refine le_trans ?_ (erfcx_ge_inv h)
  have h1 : 1 / 2 / a ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [h]
  have h2 : 1 / 2 / a ≤ 1 / √Real.pi / a := div_le_div_of_nonneg_right hI ha0.le
  have h3 := mul_le_mul (show 1 / 2 ≤ 1 - 1 / 2 / a ^ 2 by linarith only [h1]) h2 (by positivity)
    (by linarith only [h1])
  refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num) ha0.le) (by norm_num : (0 : ℝ) ≤ 1 / 2))) h3
  ring

/-- **`2^30 ≤ x ≤ 2^600`**, with a relative error. -/
theorem far64_rel {x : Binary64} (fx : Fin64 x) (h : 2 ^ 30 ≤ val x) (h2 : val x ≤ 2 ^ 600) :
    Fin64 (div64M .nearest (f64w wISP) x) ∧
      |val (div64M .nearest (f64w wISP) x) - erfcx (val x)| ≤ 1 / 2 ^ 50 * erfcx (val x) := by
  obtain ⟨f, e⟩ := far64_err fx h
  refine ⟨f, e.trans ?_⟩
  have h1 : 1 ≤ val x := le_trans (by norm_num) h
  have h3 := erfcx_ge_inv8 h1
  have h4 : 1 / 2 ^ 603 ≤ 1 / 8 / val x := by
    calc (1 : ℝ) / 2 ^ 603 = 1 / 8 / 2 ^ 600 := by norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by linarith only [h1]) h2
  have h5 := hη1000
  have h6 : (1 : ℝ) / 2 ^ 75 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 51 * (1 / 2 ^ 603) := by norm_num
  have h7 := mul_le_mul_of_nonneg_left (h4.trans h3) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
  norm_num at h5 h6 h7 ⊢
  linarith only [h5, h6, h7]

end Mathri.Special.Erfcx
