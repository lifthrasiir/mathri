/-
The error analysis of `mathri_ctanpi_pe5`: the parts of `tanh (π(u + iv))`,

  `sinh πu · cosh πu / D`  and  `sin πv · cos πv / D`,  `D = sinh² πu + cos² πv`,

in binary64, from `sinh πu` and `cosh πu` within about `4·2^-53` (`Mathri.Complex.Pi.ap_sinhF`,
`rel_coshF`) and the correctly rounded `sinpi` and `cospi`. For `|u| < 2^-30` the first numerator is
`πu`, and `u` is the last factor, so that nothing before it underflows.
-/
module

public import Mathri.Complex.Pi.F64.Main
public import Mathri.Complex.Tanh.Real
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Tanpi.F64.PE5

open FloatLib.Floats Mathri.Complex.Pi Mathri.Complex.Sinh Mathri.Complex.Tanh
open Mathri.F64 (Fin64 val d64)

private theorem p_le {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem uu_small : 0 < uu ∧ uu ≤ 1 / 2 ^ 53 := by rw [uu_eq]; norm_num

/-- `w` is `v` within `k` units of `2^-53`, relatively, and `i` of the least subnormal. -/
def Err (w : Binary64) (v k i : ℝ) : Prop :=
  Fin64 w ∧ |val w - v| ≤ k * uu * |v| + i * 2 ^ (-1074 : ℤ)

theorem Err.of_rel {w : Binary64} {v k : ℝ} (h : Rel w v (k * uu)) : Err w v k 0 :=
  ⟨h.1, by simpa using h.2⟩

theorem Err.close {w : Binary64} {v k i : ℝ} (h : Err w v k i) (hk : 0 ≤ k) (hi : 0 ≤ i)
    (hs : k + i ≤ 32) : F64.Close64 w v 5 := by
  refine close64_of_rel h.1 (mul_nonneg hk uu_small.1.le) hi h.2 ?_
  have e : k * uu * 2 ^ (53 : ℤ) = k := by
    rw [uu, mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  rw [e]; exact hs.trans (by norm_num)

/-- Replacing the value by one within `2^-55`, relatively. -/
theorem Err.trans {w : Binary64} {v v' k i : ℝ} (h : Err w v k i) (hk : 0 ≤ k) (hk1 : k ≤ 100)
    (hv : |v - v'| ≤ 1 / 4 * uu * |v'|) : Err w v' (k + 1 / 2) i := by
  refine ⟨h.1, ?_⟩
  obtain ⟨u0, u1⟩ := uu_small
  have h1 := h.2
  have h2 := abs_sub_le (val w) v v'
  have h3 := abs_sub_abs_le_abs_sub v v'
  have h4 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 (h3.trans hv))
    (mul_nonneg hk u0.le)
  have h5 : k * uu * (1 / 4 * uu * |v'|) ≤ 1 / 4 * uu * |v'| := by
    have : k * uu ≤ 1 := (mul_le_mul hk1 u1 u0.le (by norm_num)).trans (by norm_num)
    exact mul_le_of_le_one_left (by positivity) this
  generalize uu = u at *
  linarith only [h1, h2, hv, h4, h5]

/-- **A quotient**, whose value may be subnormal. -/
theorem quo {A B : Binary64} {a b k l i β : ℝ} (hA : Err A a k i) (hB : Rel B b (l * uu))
    (hk : 0 ≤ k) (hk1 : k ≤ 100) (hl : 0 ≤ l) (hl1 : l ≤ 100) (hβ : 0 ≤ β) (hβ1 : β ≤ 100)
    (hb : b ≠ 0) (hib : i ≤ β * |b|) (hq : |a / b| ≤ 2 ^ (1000 : ℤ)) :
    Err (A / B) (a / b) (101 / 100 * (k + l) + 101 / 100) (101 / 100 * β + 101 / 100) := by
  obtain ⟨u0, u1⟩ := uu_small
  have hlu : l * uu ≤ 1 / 1000 :=
    (mul_le_mul hl1 u1 u0.le (by norm_num)).trans (by norm_num)
  have hku : k * uu ≤ 1 / 1000 :=
    (mul_le_mul hk1 u1 u0.le (by norm_num)).trans (by norm_num)
  have hb0 := abs_pos.2 hb
  have hB1 : 999 / 1000 * |b| ≤ |val B| := by
    have h1 := abs_sub_abs_le_abs_sub b (val B)
    rw [abs_sub_comm] at h1
    have h2 := hB.2.trans (mul_le_mul_of_nonneg_right hlu (abs_nonneg b))
    linarith only [h1, h2]
  have hB0 : 0 < |val B| := lt_of_lt_of_le (by positivity) hB1
  have hBn := abs_pos.1 hB0
  have he : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  have he1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
  -- before rounding
  have h3 : |val A / val B - a / b| ≤ 1002 / 1000 * ((k + l) * uu * |a / b|) +
      1002 / 1000 * (β * 2 ^ (-1074 : ℤ)) := by
    have e : val A / val B - a / b = ((val A - a) - a / b * (val B - b)) / val B := by
      field_simp; ring
    rw [e, abs_div, div_le_iff₀ hB0]
    have h1 := abs_sub (val A - a) (a / b * (val B - b))
    have h2 : |a / b * (val B - b)| ≤ |a / b| * (l * uu * |b|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB.2 (abs_nonneg _)
    have h4 : |a| = |a / b| * |b| := by rw [← abs_mul, div_mul_cancel₀ _ hb]
    have h5 := hA.2
    rw [h4] at h5
    have h6 := mul_le_mul_of_nonneg_right hib he.le
    have h7 := mul_le_mul_of_nonneg_left hB1
      (show 0 ≤ 1002 / 1000 * ((k + l) * uu * |a / b|) + 1002 / 1000 * (β * 2 ^ (-1074 : ℤ)) by
        positivity)
    have h8 : 0 ≤ (k + l) * uu * |a / b| * |b| := by positivity
    have h9 : 0 ≤ β * 2 ^ (-1074 : ℤ) * |b| := by positivity
    linarith only [h1, h2, h5, h6, h7, h8, h9]
  have hkl : (k + l) * uu * |a / b| ≤ 1 / 500 * |a / b| :=
    mul_le_mul_of_nonneg_right (by linarith only [hlu, hku]) (abs_nonneg _)
  have hβe : β * 2 ^ (-1074 : ℤ) ≤ 100 * 1 := mul_le_mul hβ1 he1 he.le (by norm_num)
  have h4 : |val A / val B| ≤ 1003 / 1000 * |a / b| + 1002 / 1000 * (β * 2 ^ (-1074 : ℤ)) := by
    have := abs_sub_abs_le_abs_sub (val A / val B) (a / b)
    linarith only [this, h3, hkl, abs_nonneg (a / b)]
  have hf := F64.div_fin hA.1 hB.1 hBn (h4.trans (by
    have h1 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (23 : ℤ) * 2 ^ (1000 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have h2 : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
    rw [h1, show (2 : ℝ) ^ (23 : ℤ) = 8388608 by norm_num]
    generalize (2 : ℝ) ^ (1000 : ℤ) = z at *
    linarith only [hβe, hq, h2]))
  have hr : |val (A / B) - val A / val B| ≤ uu * |val A / val B| + 2 ^ (-1074 : ℤ) :=
    rn_abs_err ⟨hf, F64.div_val hB.1 hf⟩
  refine ⟨hf, ?_⟩
  have h5 := abs_sub_le (val (A / B)) (val A / val B) (a / b)
  have h6 := mul_le_mul_of_nonneg_left h4 u0.le
  have h7 : uu * (1002 / 1000 * (β * 2 ^ (-1074 : ℤ))) ≤ 1 / 1000 * (β * 2 ^ (-1074 : ℤ)) := by
    have := mul_le_mul_of_nonneg_right (show uu * (1002 / 1000) ≤ 1 / 1000 by
      refine (mul_le_mul_of_nonneg_right u1 (by norm_num)).trans (by norm_num))
      (show 0 ≤ β * 2 ^ (-1074 : ℤ) by positivity)
    linarith only [this]
  have h8 : 0 ≤ (k + l) * uu * |a / b| := by positivity
  have h9 : 0 ≤ uu * |a / b| := by positivity
  have h10 : 0 ≤ β * 2 ^ (-1074 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (-1074 : ℤ) = e at *
  linarith only [h5, h3, hr, h6, h7, h8, h9, h10, he]

/-! ## The factors -/

section
variable {sh ch s c : Binary64 → Binary64} {u v : Binary64}

private theorem aux_mul {w z S C t d1 d2 X : ℝ} (he : 0 < z) (a6 : z * C ≤ z * 1)
    (a3 : t * d2 ≤ t * (w * C)) (a9 : w * (w * (S * C)) ≤ 1 / 1000 * (w * (S * C)))
    (a2 : d1 * C ≤ (w * S + z) * C) (a5 : (t - S) * (w * C) ≤ (w * S + z) * (w * C))
    (a8 : z * (w * C) ≤ z * (1 / 1000)) (a1 : X ≤ d1 * C + t * d2) (h : 0 ≤ w * (S * C)) :
    X ≤ 21 / 10 * w * (S * C) + 101 / 100 * z := by
  linarith only [a1, a2, a3, a5, a6, a8, a9, h, he]

private theorem aux_sq {q t z y d X : ℝ} (hzz : z * z ≤ y) (hze : t * z ≤ y) (hy : 0 < y)
    (c1 : X ≤ d * d + 2 * (t * d)) (c2 : d * d ≤ (4 * q * t + z) * (4 * q * t + z))
    (c3 : t * d ≤ t * (4 * q * t + z)) (c4 : 4 * q * (q * (t * t)) ≤ 1 / 1000 * (q * (t * t)))
    (c5 : 4 * q * (t * z) ≤ 1 / 1000 * (t * z)) (c6 : 0 ≤ q * (t * t)) :
    X ≤ 81 / 10 * q * (t * t) + 9 * y := by
  linarith only [c1, c2, c3, c4, c5, c6, hze, hzz, hy]

/-- `sin πv · cos πv`: relatively, or next to a zero `v`. -/
theorem n2_ok (hs : Mathri.Pi.SinPiSpec64 s none) (hc : Mathri.Pi.CosPiSpec64 c none)
    (hv : Fin64 v) :
    Err (s v * c v) (Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v)) (32 / 10) 0 ∨
    Err (s v * c v) (Real.sin (Real.pi * val v) * Real.cos (Real.pi * val v)) (32 / 10) 3 ∧
      9 / 10 ≤ |Real.cos (Real.pi * val v)| := by
  obtain ⟨u0, u1⟩ := uu_small
  have rc := rel_cospi hc hv
  have hc1 := Real.abs_cos_le_one (Real.pi * val v)
  have hs1 := Real.abs_sin_le_one (Real.pi * val v)
  by_cases h : val v = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ |val v|
  · left
    have rs := rel_sinpi hs hv (h.imp_right ((p_le (by norm_num)).trans ·))
    refine .of_rel (rs.mul rc u0.le ?_ ?_ ?_)
    · rw [uu_eq]; norm_num
    · by_cases hi : ∃ n : ℤ, val v = n
      · obtain ⟨n, hn⟩ := hi
        left; rw [hn, sin_pi_int, zero_mul]
      by_cases hj : ∃ n : ℤ, val v = n + 1 / 2
      · obtain ⟨n, hn⟩ := hj
        left; rw [hn, cos_pi_half, mul_zero]
      right
      have h1 := sin_pi_lower (F64.onGrid_val hv) fun n h => hi ⟨n, h⟩
      have h2 := cos_pi_lower (F64.onGrid_val hv) fun n h => hj ⟨n, h⟩
      have h3 := h.resolve_left fun h => hi ⟨0, by rw [h, Int.cast_zero]⟩
      have h4 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Real.sin (Real.pi * val v)| := by
        refine le_trans (le_min ?_ (p_le (by norm_num))) h1
        linarith only [h3, abs_nonneg (val v)]
      unfold Nml
      rw [abs_mul]
      constructor
      · refine le_trans ?_ (mul_le_mul h4 h2 (by positivity) (abs_nonneg _))
        rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
      · refine (mul_le_mul hs1 hc1 (abs_nonneg _) zero_le_one).trans ?_
        rw [one_mul, ← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
    · rw [show (2 : ℝ) ^ (-53 : ℤ) = uu from rfl, uu_eq]; norm_num
  · right
    obtain ⟨h0, h1⟩ := not_or.1 h
    have h1 := (not_le.1 h1).le
    have hp := Real.pi_lt_four
    have ht : |Real.pi * val v| ≤ 1 / 100 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have h2 : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-20 : ℤ) := p_le (by norm_num)
      refine (mul_le_mul hp.le (h1.trans h2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hc9 : 9 / 10 ≤ |Real.cos (Real.pi * val v)| := by
      have h2 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * val v)
      have h3 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at h3
      exact le_trans (by linarith only [h2, h3]) (le_abs_self _)
    refine ⟨?_, hc9⟩
    -- `sinpi` with its absolute error
    have hn : ∀ n : ℤ, val v ≠ n := fun n hn => by
      have h2 : |(n : ℝ)| < 1 := by
        rw [← hn]; exact lt_of_le_of_lt (h1.trans (p_le (show (-900 : ℤ) ≤ -1 by norm_num)))
          (by norm_num)
      have h3 : n = 0 := by
        rw [← Int.cast_abs] at h2
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      exact h0 (by rw [hn, h3, Int.cast_zero])
    obtain ⟨fs, es⟩ := hs.1 v hv hn
    have es : |val (s v) - Real.sin (Real.pi * val v)| ≤
      uu * |Real.sin (Real.pi * val v)| + 2 ^ (-1074 : ℤ) := rn_abs_err ⟨fs, es⟩
    have ec := rc.2
    set S := Real.sin (Real.pi * val v)
    set C := Real.cos (Real.pi * val v)
    have he : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    have h5 : |val (s v) * val (c v) - S * C| ≤ 21 / 10 * uu * |S * C| +
        101 / 100 * 2 ^ (-1074 : ℤ) := by
      have e : val (s v) * val (c v) - S * C =
          (val (s v) - S) * C + val (s v) * (val (c v) - C) := by ring
      have a1 := abs_add_le ((val (s v) - S) * C) (val (s v) * (val (c v) - C))
      rw [← e, abs_mul, abs_mul] at a1
      have a2 := mul_le_mul_of_nonneg_right es (abs_nonneg C)
      have a3 := mul_le_mul_of_nonneg_left ec (abs_nonneg (val (s v)))
      have a4 := abs_sub_abs_le_abs_sub (val (s v)) S
      have a5 := mul_le_mul_of_nonneg_right (a4.trans es) (mul_nonneg u0.le (abs_nonneg C))
      have a6 := mul_le_mul_of_nonneg_left hc1 he.le
      have a7 : uu * |C| ≤ 1 / 1000 :=
        (mul_le_mul u1 hc1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have a8 := mul_le_mul_of_nonneg_left a7 he.le
      have a9 := mul_le_mul_of_nonneg_right (show uu ≤ 1 / 1000 from u1.trans (by norm_num))
        (mul_nonneg u0.le (mul_nonneg (abs_nonneg S) (abs_nonneg C)))
      rw [abs_mul]
      exact aux_mul he a6 a3 a9 a2 a5 a8 a1
        (mul_nonneg u0.le (mul_nonneg (abs_nonneg S) (abs_nonneg C)))
    have hSC : |S * C| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_mul hs1 hc1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have he1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 100 :=
      (p_le (show (-1074 : ℤ) ≤ -10 by norm_num)).trans (by norm_num)
    have a4 := abs_sub_abs_le_abs_sub (val (s v) * val (c v)) (S * C)
    have a5 : 21 / 10 * uu * |S * C| ≤ 1 / 1000 * |S * C| :=
      mul_le_mul_of_nonneg_right (by rw [uu_eq]; norm_num) (abs_nonneg _)
    have hf := F64.mul_fin fs rc.1 (le_trans (b := 2) (by linarith only [h5, a4, a5, hSC, he1])
      (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (p_le (by norm_num))))
    have hr : |val (s v * c v) - val (s v) * val (c v)| ≤ uu * |val (s v) * val (c v)| +
      2 ^ (-1074 : ℤ) := rn_abs_err ⟨hf, F64.mul_val hf⟩
    refine ⟨hf, ?_⟩
    have a6 := abs_sub_le (val (s v * c v)) (val (s v) * val (c v)) (S * C)
    have a7 := mul_le_mul_of_nonneg_left (a4.trans h5) u0.le
    have a8 := mul_le_mul_of_nonneg_left a5 u0.le
    have a9 := mul_le_mul_of_nonneg_right (show uu ≤ 1 / 1000 from u1.trans (by norm_num)) he.le
    have a10 := mul_nonneg u0.le (abs_nonneg (S * C))
    generalize (2 : ℝ) ^ (-1074 : ℤ) = z at *
    generalize uu = w at *
    linarith only [h5, hr, a6, a7, a8, a9, a10, he]

/-- `sinh πu`, away from the subnormals. -/
theorem s_rel (hsh : Mathri.Sinh.SinhSpec64CR sh) (hch : Mathri.Sinh.CoshSpec64CR ch) (hu : Fin64 u)
    (h : |val u| ≤ 222) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Real.sinh (Real.pi * val u)|) :
    Rel (sinhF sh ch u) (Real.sinh (Real.pi * val u)) (41 / 10 * uu) := by
  obtain ⟨f, e⟩ := ap_sinhF hu h hsh hch
  refine ⟨f, e.trans ?_⟩
  have h2 : (1 : ℝ) * 2 ^ (-1074 : ℤ) ≤ 1 / 10 * uu * 2 ^ (-900 : ℤ) := by
    rw [show (-1074 : ℤ) = -174 + -900 by norm_num, zpow_add₀ (by norm_num), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [uu_eq]; norm_num
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1
    (mul_nonneg (by norm_num) uu_small.1.le))
  linarith only [h3]

/-- The denominator as computed. -/
def dF (sh ch c : Binary64 → Binary64) (u v : Binary64) : Binary64 :=
  sinhF sh ch u * sinhF sh ch u + c v * c v

theorem den_eq (T Y : ℝ) :
    den T Y = Real.sinh T * Real.sinh T + Real.cos Y * Real.cos Y := by unfold den; ring

/-- `|u| ≤ 20`. -/
theorem hyp_20 (h : |val u| ≤ 20) : Real.cosh (Real.pi * val u) ≤ 2 ^ (92 : ℤ) := by
  have h1 : |Real.pi * val u| ≤ 63 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul Real.pi_lt_d2.le h (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  exact (cosh_le_exp_abs _).trans (by
    have := exp_le_two_pow 92 (h1.trans (by norm_num))
    rwa [← zpow_natCast] at this)

theorem d_ok (hsh : Mathri.Sinh.SinhSpec64CR sh) (hch : Mathri.Sinh.CoshSpec64CR ch)
    (hc : Mathri.Pi.CosPiSpec64 c none) (hu : Fin64 u) (hv : Fin64 v) (h : |val u| ≤ 20)
    (hD : (2 : ℝ) ^ (-200 : ℤ) ≤ den (Real.pi * val u) (Real.pi * val v)) :
    Rel (dF sh ch c u v) (den (Real.pi * val u) (Real.pi * val v)) (104 / 10 * uu) ∧
      den (Real.pi * val u) (Real.pi * val v) ≤ 2 ^ (185 : ℤ) := by
  obtain ⟨u0, u1⟩ := uu_small
  have hsc := (abs_sinh_le_cosh (Real.pi * val u)).trans (hyp_20 h)
  have aS := ap_sinhF hu (h.trans (by norm_num)) hsh hch
  have rc := rel_cospi hc hv
  unfold dF
  rw [den_eq] at hD ⊢
  set S := sinhF sh ch u
  set σ := Real.sinh (Real.pi * val u)
  set C := Real.cos (Real.pi * val v)
  have hc1 : |C| ≤ 1 := Real.abs_cos_le_one _
  have hσ2 := mul_self_nonneg σ
  have hC2 := mul_self_nonneg C
  have hσ3 : σ * σ ≤ 2 ^ (184 : ℤ) := by
    rw [← abs_mul_abs_self, show (184 : ℤ) = 92 + 92 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul hsc hsc (abs_nonneg _) (by positivity)
  have hC3 : C * C ≤ 1 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hc1 hc1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have hM : (2 : ℝ) ^ (184 : ℤ) + 1 ≤ 2 ^ (185 : ℤ) := by norm_num
  have hDb : σ * σ + C * C ≤ 2 ^ (185 : ℤ) := (add_le_add hσ3 hC3).trans hM
  refine ⟨?_, hDb⟩
  -- the squares, with an absolute error below every denominator
  have sq : ∀ {W : Binary64} {w k : ℝ}, 0 ≤ k → k ≤ 4 →
      Fin64 W ∧ |val W - w| ≤ k * uu * |w| + 2 ^ (-1074 : ℤ) → |w| ≤ 2 ^ (92 : ℤ) →
      Fin64 (W * W) ∧ |val (W * W) - w * w| ≤ 92 / 10 * uu * (w * w) + 2 ^ (-900 : ℤ) := by
    intro W w k hk hk1 hW hw
    have he : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    have b1 : |val W - w| ≤ 4 * uu * |w| + 2 ^ (-1074 : ℤ) :=
      hW.2.trans (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk1 u0.le) (abs_nonneg _)) le_rfl)
    have b2 : 4 * uu ≤ 1 / 1000 := by rw [uu_eq]; norm_num
    have hw0 := abs_nonneg w
    have hz : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
    have ez : (2 : ℝ) ^ (92 : ℤ) * 2 ^ (-1074 : ℤ) = 2 ^ (-982 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; norm_num
    have hze : |w| * 2 ^ (-1074 : ℤ) ≤ 2 ^ (-982 : ℤ) := by
      rw [← ez]; exact mul_le_mul_of_nonneg_right hw he.le
    have hzz : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ) ≤ 2 ^ (-982 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
    have hz1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-982 : ℤ) := p_le (by norm_num)
    have hz2 : (2 : ℝ) ^ (-982 : ℤ) * 100 ≤ 2 ^ (-900 : ℤ) := by
      rw [show (-900 : ℤ) = -982 + 82 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have e1 : val W * val W - w * w = (val W - w) * (val W - w) + 2 * (w * (val W - w)) := by ring
    have b3 : |val W * val W - w * w| ≤ 81 / 10 * uu * (w * w) + 9 * 2 ^ (-982 : ℤ) := by
      have c1 := abs_add_le ((val W - w) * (val W - w)) (2 * (w * (val W - w)))
      rw [← e1, abs_mul, abs_mul 2, abs_two, abs_mul w] at c1
      have c2 := mul_le_mul b1 b1 (abs_nonneg _) (by positivity)
      have c3 := mul_le_mul_of_nonneg_left b1 hw0
      have c4 := mul_le_mul_of_nonneg_right b2 (mul_nonneg u0.le (mul_nonneg hw0 hw0))
      have c5 := mul_le_mul_of_nonneg_right b2 (mul_nonneg hw0 he.le)
      have c6 := mul_nonneg u0.le (mul_nonneg hw0 hw0)
      have := aux_sq hzz hze (he.trans_le hz1) c1 c2 c3 c4 c5 c6
      rwa [abs_mul_abs_self w] at this
    have hw2 : w * w ≤ 2 ^ (184 : ℤ) := by
      rw [← abs_mul_abs_self, show (184 : ℤ) = 92 + 92 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul hw hw hw0 (by positivity)
    have hw3 := mul_self_nonneg w
    have b4 := abs_sub_abs_le_abs_sub (val W * val W) (w * w)
    rw [abs_of_nonneg hw3] at b4
    have b5 : 81 / 10 * uu * (w * w) ≤ 1 / 100 * (w * w) :=
      mul_le_mul_of_nonneg_right (by rw [uu_eq]; norm_num) hw3
    have b6 : 9 * (2 : ℝ) ^ (-982 : ℤ) ≤ 2 ^ (-900 : ℤ) := by
      have : (0 : ℝ) < 2 ^ (-982 : ℤ) := by positivity
      linarith only [hz2, this]
    have hf := F64.mul_fin hW.1 hW.1 (le_trans (b := 2 * 2 ^ (184 : ℤ) + 1) (by
        have : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 := by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
        linarith only [b3, b4, b5, b6, hw2, hw3, this])
      (le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (200 : ℤ)) (p_le (by norm_num))))
    have hr : |val (W * W) - val W * val W| ≤ uu * |val W * val W| + 2 ^ (-1074 : ℤ) :=
      rn_abs_err ⟨hf, F64.mul_val hf⟩
    refine ⟨hf, ?_⟩
    have b7 := abs_sub_le (val (W * W)) (val W * val W) (w * w)
    have b8 := mul_le_mul_of_nonneg_left (b4.trans b3) u0.le
    have b9 := mul_le_mul_of_nonneg_left b5 u0.le
    have b10 := mul_nonneg u0.le hw3
    have b11 := mul_le_mul_of_nonneg_right (show uu ≤ 1 by rw [uu_eq]; norm_num)
      (show (0 : ℝ) ≤ 2 ^ (-982 : ℤ) by positivity)
    have b12 : (0 : ℝ) < 2 ^ (-982 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-982 : ℤ) = y at *
    generalize (2 : ℝ) ^ (-1074 : ℤ) = z at *
    generalize (2 : ℝ) ^ (-900 : ℤ) = x at *
    generalize uu = q at *
    linarith only [b3, hr, b7, b8, b9, b10, b11, b12, hz1, hz2]
  obtain ⟨f1, e1⟩ := sq (by norm_num) le_rfl ⟨aS.1, by simpa using aS.2⟩ hsc
  obtain ⟨f2, e2⟩ := sq (W := c v) (w := C) zero_le_one (by norm_num)
    ⟨rc.1, rc.2.trans (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))⟩
    (hc1.trans (by norm_num))
  have hD0 : 0 ≤ σ * σ + C * C := add_nonneg hσ2 hC2
  have hz : |val (S * S) + val (c v * c v) - (σ * σ + C * C)| ≤
      93 / 10 * uu * |σ * σ + C * C| := by
    have a1 := abs_add_le (val (S * S) - σ * σ) (val (c v * c v) - C * C)
    rw [show val (S * S) - σ * σ + (val (c v * c v) - C * C) =
      val (S * S) + val (c v * c v) - (σ * σ + C * C) by ring] at a1
    have a2 : 2 * (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 10 * uu * (σ * σ + C * C) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num) u0.le))
      rw [show (-900 : ℤ) = -700 + -200 by norm_num, zpow_add₀ (by norm_num), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left (p_le (show (-700 : ℤ) ≤ -100 by norm_num)) zero_le_two).trans ?_
      rw [uu_eq]; norm_num
    rw [abs_of_nonneg hD0]
    linarith only [a1, a2, e1, e2]
  refine .of_op (by rw [uu_eq]; norm_num) hz (.inr ⟨?_, ?_⟩)
    (fun h => ⟨F64.add_fin f1 f2 h, F64.add_val (F64.add_fin f1 f2 h)⟩)
    (by rw [show (2 : ℝ) ^ (-53 : ℤ) = uu from rfl, uu_eq]; norm_num)
  · rw [abs_of_nonneg hD0]; exact (p_le (by norm_num)).trans hD
  · rw [abs_of_nonneg hD0]; exact hDb.trans (p_le (by norm_num))

end

end Mathri.Complex.Tanpi.F64.PE5
