/-
The real analysis under `mathri_tanh_p2_tab` (`Mathri.Sinh.F64.P2.TanhTab`): the rational approximation
of `tanh R`, the slope of `tanh` over the rows, and the quotient against the addition theorem.
-/
module

public import Mathri.Sinh.Spec
import FloatLib.Tactic.Interval
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Exp

/-- The unit of the errors. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-! ## The rational approximation -/

noncomputable def t2P : ℝ := 4803682744986021 / 72057594037927936
noncomputable def t2Q : ℝ := 7205720186910267 / 18014398509481984

/-- `(1 + t2P·w)·C(w) - (1 + t2Q·w)·S(w)`, `C` and `S` the Taylor polynomials of `cosh R` and
`sinh R/R` in `w = R²` to degree 4. -/
noncomputable def t2G (w : ℝ) : ℝ :=
  w * ((t2P - t2Q + 1 / 3) + w * ((t2P / 2 + 1 / 24 - t2Q / 6 - 1 / 120) + w * ((t2P / 24 + 1 / 720 -
    t2Q / 120 - 1 / 5040) + w * ((t2P / 720 + 1 / 40320 - t2Q / 5040 - 1 / 362880) +
      w * (t2P / 40320 - t2Q / 362880)))))

theorem t2G_a {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (1 / 1024)) : |t2G w| ≤ 381 * e₅₃ := by
  unfold t2G t2P t2Q
  interval (depth := 14) (precision := 128)

theorem t2G_b {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (1 / 4096)) : |t2G w| ≤ 67 * e₅₃ := by
  unfold t2G t2P t2Q
  interval (depth := 14) (precision := 128)

/-- `R·(1 + t2P·R²)/(1 + t2Q·R²)` against `tanh R`. -/
theorem t2_rat {R K : ℝ} (hR : |R| ≤ 1 / 32) (hK : |t2G (R * R)| ≤ K) :
    |R * (1 + t2P * (R * R)) - (1 + t2Q * (R * R)) * Real.tanh R| ≤ |R| * (K + e₅₃) := by
  have b1 := Real.exp_bound (x := R) (hR.trans (by norm_num)) (n := 10) (by norm_num)
  have b2 := Real.exp_bound (x := -R) (by rw [abs_neg]; exact hR.trans (by norm_num)) (n := 10)
    (by norm_num)
  rw [abs_neg] at b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  have h9 : |R| ^ 10 ≤ |R| * (1 / 32) ^ 9 := by
    rw [show |R| ^ 10 = |R| * |R| ^ 9 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg R) hR 9) (abs_nonneg R)
  have hR0 := abs_nonneg R
  set C : ℝ := 1 + R ^ 2 / 2 + R ^ 4 / 24 + R ^ 6 / 720 + R ^ 8 / 40320 with hCd
  set S : ℝ := R + R ^ 3 / 6 + R ^ 5 / 120 + R ^ 7 / 5040 + R ^ 9 / 362880 with hSd
  obtain ⟨u1, u2⟩ := abs_le.1 b1
  obtain ⟨u3, u4⟩ := abs_le.1 b2
  have hC : |Real.cosh R - C| ≤ |R| * (e₅₃ / 100) := by
    rw [Real.cosh_eq, abs_le]; push_cast at u1 u2 u3 u4; norm_num at u1 u2 u3 u4 h9 ⊢
    constructor <;> linarith only [u1, u2, u3, u4, h9, hR0, hCd]
  have hS : |Real.sinh R - S| ≤ |R| * (e₅₃ / 100) := by
    rw [Real.sinh_eq, abs_le]; push_cast at u1 u2 u3 u4; norm_num at u1 u2 u3 u4 h9 ⊢
    constructor <;> linarith only [u1, u2, u3, u4, h9, hR0, hSd]
  have hw : |R * R| ≤ 1 / 1024 := (pm hR hR).trans (by norm_num)
  have kp : |t2P| ≤ 1 := by unfold t2P; norm_num [abs_le]
  have kq : |t2Q| ≤ 1 := by unfold t2Q; norm_num [abs_le]
  have n1 : |R * (1 + t2P * (R * R))| ≤ 2 := by
    have := pm hR ((abs_add_le 1 (t2P * (R * R))).trans (add_le_add abs_one.le (pm kp hw)))
    exact this.trans (by norm_num)
  have n2 : |1 + t2Q * (R * R)| ≤ 2 :=
    ((abs_add_le 1 (t2Q * (R * R))).trans (add_le_add abs_one.le (pm kq hw))).trans (by norm_num)
  have hc := Real.one_le_cosh R
  have hc0 := Real.cosh_pos R
  have e : (R * (1 + t2P * (R * R)) - (1 + t2Q * (R * R)) * Real.tanh R) * Real.cosh R =
      R * t2G (R * R) + R * (1 + t2P * (R * R)) * (Real.cosh R - C) -
        (1 + t2Q * (R * R)) * (Real.sinh R - S) := by
    have : Real.tanh R * Real.cosh R = Real.sinh R := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp
    rw [sub_mul, mul_assoc (1 + t2Q * (R * R)), this]
    unfold t2G; ring
  have a1 := pm (le_refl |R|) hK
  have a2 := pm n1 hC
  have a3 := pm n2 hS
  have b3 := abs_sub (R * t2G (R * R) + R * (1 + t2P * (R * R)) * (Real.cosh R - C))
    ((1 + t2Q * (R * R)) * (Real.sinh R - S))
  have b4 := abs_add_le (R * t2G (R * R)) (R * (1 + t2P * (R * R)) * (Real.cosh R - C))
  rw [← e, abs_mul, abs_of_pos hc0] at b3
  have b5 := le_mul_of_one_le_right
    (abs_nonneg (R * (1 + t2P * (R * R)) - (1 + t2Q * (R * R)) * Real.tanh R)) hc
  norm_num [-abs_mul] at a1 a2 a3 ⊢; linarith only [a1, a2, a3, b3, b4, b5, hR0]

/-! ## The rows -/

/-- The addition theorem over the denominator `q`. -/
theorem tanh_add_q {c R q : ℝ} (hq : q ≠ 0) :
    Real.tanh (c + R) = Real.tanh c + (1 - Real.tanh c ^ 2) * (q * Real.tanh R) /
      (q + Real.tanh c * (q * Real.tanh R)) := by
  have p1 := (Real.cosh_pos c).ne'
  have p2 := (Real.cosh_pos R).ne'
  have p3 := (Real.cosh_pos (c + R)).ne'
  have h1 : 1 + Real.tanh c * Real.tanh R = Real.cosh (c + R) / (Real.cosh c * Real.cosh R) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.cosh_add]; field_simp
  have h2 : 1 + Real.tanh c * Real.tanh R ≠ 0 := by
    rw [h1]; exact div_ne_zero p3 (mul_ne_zero p1 p2)
  have h3 : Real.tanh (c + R) = (Real.tanh c + Real.tanh R) / (1 + Real.tanh c * Real.tanh R) := by
    rw [h1, Real.tanh_eq_sinh_div_cosh (c + R), Real.sinh_add, Real.tanh_eq_sinh_div_cosh c,
      Real.tanh_eq_sinh_div_cosh R]
    field_simp
  have h4 : q + Real.tanh c * (q * Real.tanh R) = q * (1 + Real.tanh c * Real.tanh R) := by ring
  rw [h3, h4]
  field_simp
  ring

/-- `(1 - tanh² c)·c ≤ tanh c`, and above 2 the slope is below `3/40`. -/
theorem tanh_slope {c : ℝ} (hc : 0 < c) : (1 - Real.tanh c ^ 2) * c ≤ Real.tanh c ∧
    0 < 1 - Real.tanh c ^ 2 ∧ 1 - Real.tanh c ^ 2 ≤ 1 ∧ 0 ≤ Real.tanh c ∧ Real.tanh c ≤ 1 ∧
      (2 ≤ c → 1 - Real.tanh c ^ 2 ≤ 74 / 1000) := by
  have h0 := Real.cosh_pos c
  have h1 := Real.one_le_cosh c
  have h2 : c ≤ Real.sinh c := Real.self_le_sinh_iff.2 hc.le
  have e : 1 - Real.tanh c ^ 2 = 1 / Real.cosh c ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, eq_div_iff (by positivity), sub_mul,
      div_mul_cancel₀ _ (by positivity), Real.cosh_sq]
    ring
  have ht : Real.tanh c = Real.sinh c / Real.cosh c := Real.tanh_eq_sinh_div_cosh c
  have hs0 : 0 ≤ Real.sinh c := hc.le.trans h2
  refine ⟨?_, by rw [e]; positivity, ?_, by rw [ht]; positivity, ?_, fun h => ?_⟩
  · rw [e, ht, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) h0]
    have a1 := mul_le_mul_of_nonneg_right h2 h0.le
    have a2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hs0 h0.le)
    rw [show Real.sinh c * Real.cosh c ^ 2 = Real.sinh c * Real.cosh c * Real.cosh c by ring]
    linarith only [a1, a2]
  · linarith only [sq_nonneg (Real.tanh c)]
  · rw [ht, div_le_one h0]; exact (Real.sinh_lt_cosh c).le
  · have h3 : (737 / 200 : ℝ) ≤ Real.cosh c := by
      have e1 : (27182 / 10000 : ℝ) ^ 2 ≤ Real.exp c := by
        refine (pow_le_pow_left₀ (by norm_num)
          (show (27182 / 10000 : ℝ) ≤ Real.exp 1 by have := Real.exp_one_gt_d9; linarith only [this]) 2).trans ?_
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith only [h])
      have e2 := Real.exp_pos (-c)
      have e3 := Real.add_one_le_exp (-c)
      rw [Real.cosh_eq]
      have := Real.cosh_sq c
      norm_num at e1; linarith only [e1, e2]
    rw [e, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by norm_num) h3 2
    norm_num at this ⊢; linarith only [this]

/-! ## The correction -/

/-- **The quotient**: `m/d` against `a·N/(q + t·N)`, `ν ≈ N`, `m ≈ A·ν`, `d ≈ q + T·ν`. -/
theorem t2_quot {a A t T N ν m d q r K : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1)
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 32) (hK0 : 0 ≤ K) (hKr : r * K ≤ 12 * e₅₃) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hT : |T - t| ≤ 2 * e₅₃) (hAa : |A - a| ≤ 101 / 100 * e₅₃ * A + 1 / 2 ^ 100)
    (hN : |N| ≤ 101 / 100 * r) (hν : |ν - N| ≤ r * (K + 3 * e₅₃) + 1 / 2 ^ 150)
    (hq0 : 1 ≤ q) (hm : |m - A * ν| ≤ e₅₃ * |A * ν| + 1 / 2 ^ 200)
    (hd : |d - (q + T * ν)| ≤ 21 / 10 * e₅₃) :
    95 / 100 ≤ d ∧ |m / d - a * N / (q + t * N)| ≤ A * r * (107 / 100 * K + 24 * e₅₃) + 1 / 2 ^ 97 := by
  have hNs : |N| ≤ 1 / 31 := hN.trans (by linarith only [hr])
  have hE : |ν - N| ≤ 13 * e₅₃ := by
    refine hν.trans ?_
    norm_num at hKr ⊢; linarith only [hKr, hr]
  have hνs : |ν| ≤ 1 / 30 := by have := abs_le_of_sub hE; norm_num at this ⊢; linarith only [this, hNs]
  -- the denominators
  have htN : |t * N| ≤ 1 / 31 := (pm (abs_le.2 ⟨by linarith only [ht0], ht1⟩) hNs).trans (by norm_num)
  set D := q + t * N with hD
  have hD1 : 96 / 100 ≤ D := by linarith only [(abs_le.1 htN).1, hq0, hD]
  have ed : |d - D| ≤ 16 * e₅₃ := by
    have s : d - D = (d - (q + T * ν)) + ((T - t) * ν + t * (ν - N)) := by rw [hD]; ring
    have a1 := pm hT hνs
    have a2 := pm (abs_le.2 ⟨by linarith only [ht0], ht1⟩ : |t| ≤ 1) hE
    have b1 := abs_add_le (d - (q + T * ν)) ((T - t) * ν + t * (ν - N))
    have b2 := abs_add_le ((T - t) * ν) (t * (ν - N))
    rw [s]; norm_num [-abs_mul] at a1 a2 hd ⊢; linarith only [a1, a2, b1, b2, hd]
  have hd1 : 95 / 100 ≤ d := by
    have := (abs_le.1 ed).1; norm_num at this ⊢; linarith only [this, hD1]
  refine ⟨hd1, ?_⟩
  have hd0 : 0 < d := by linarith only [hd1]
  have hD0 : 0 < D := by linarith only [hD1]
  have hAr : 0 ≤ A * r := mul_nonneg hA0.le hr0
  have aA : |A| ≤ A := (abs_of_pos hA0).le
  -- the numerator
  have x1 : |A * (ν - N)| ≤ A * r * (K + 3 * e₅₃) + 1 / 2 ^ 150 := by
    have := pm aA hν
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_right hA1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 150)
    linarith only [this]
  have x2 : |A * N| ≤ 101 / 100 * (A * r) := (pm aA hN).trans (by linarith only [])
  have hAK : A * r * K ≤ 1 / 100 * e₅₃ * 1200 := by
    have h1 := mul_le_mul_of_nonneg_left hKr hA0.le
    have h2 := mul_le_mul_of_nonneg_right hA1 (by positivity : (0 : ℝ) ≤ 12 * e₅₃)
    norm_num at h1 h2 ⊢; linarith only [h1, h2]
  have em : |m - a * N| ≤ A * r * (K + 52 / 10 * e₅₃) + 1 / 2 ^ 99 := by
    have s : m - a * N = (m - A * ν) + (A * (ν - N) + (A - a) * N) := by ring
    have a1 := pm hAa hN
    have b1 := abs_add_le (m - A * ν) (A * (ν - N) + (A - a) * N)
    have b2 := abs_add_le (A * (ν - N)) ((A - a) * N)
    have b3 : |A * ν| ≤ |A * N| + |A * (ν - N)| := by
      rw [show A * ν = A * N + A * (ν - N) by ring]; exact abs_add_le _ _
    rw [s]
    have a1' : |(A - a) * N| ≤ 1021 / 1000 * e₅₃ * (A * r) + 1 / 2 ^ 100 := by
      refine a1.trans ?_
      have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
      norm_num at this ⊢; linarith only [this, hAr]
    have h3 : 0 ≤ A * r * K := mul_nonneg hAr hK0
    have h4 : A * r ≤ 1 := by
      have := mul_le_mul hA1 hr hr0 (by norm_num); linarith only [this]
    norm_num [-abs_mul] at x1 hm a1' hAK ⊢
    linarith only [x1, x2, hm, a1', b1, b2, b3, hAK, hAr, h3, h4]
  have haN : |a * N| ≤ 102 / 100 * (A * r) + 1 / 2 ^ 100 := by
    have s : a * N = A * N - (A - a) * N := by ring
    have a1 := pm hAa hN
    have b1 := abs_sub (A * N) ((A - a) * N)
    rw [s]
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100)
    norm_num [-abs_mul] at a1 this ⊢; linarith only [a1, b1, x2, this, hAr]
  -- together
  have e : m / d - a * N / D = ((m - a * N) + a * N / D * (D - d)) / d := by field_simp; ring
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  have y1 : |a * N / D| ≤ 107 / 100 * (A * r) + 1 / 2 ^ 99 := by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have := mul_le_mul_of_nonneg_left hD1
      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 107 / 100) hAr)
        (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 99))
    norm_num [-abs_mul] at this haN ⊢; linarith only [this, haN, hAr]
  have y2 := pm y1 (show |D - d| ≤ 16 * e₅₃ by rw [abs_sub_comm]; exact ed)
  have b1 := abs_add_le (m - a * N) (a * N / D * (D - d))
  have h3 : 0 ≤ A * r * K := mul_nonneg hAr hK0
  have y3 := mul_le_mul_of_nonneg_left hd1
    (add_nonneg (mul_nonneg hAr (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 107 / 100) hK0)
      (by positivity : (0 : ℝ) ≤ 24 * e₅₃))) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 97))
  norm_num [-abs_mul] at em y2 y3 ⊢
  linarith only [em, y2, y3, b1, h3, hAr]

end Mathri.Sinh
