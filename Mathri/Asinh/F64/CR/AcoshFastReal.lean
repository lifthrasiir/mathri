/-
The arguments of Ziv's test in the binary64 `acosh_cr`'s fast path, on real numbers: `log X + c` is
within `2^-68·acosh a` of `acosh a`, with `|c| ≤ 2^-20·acosh a` (as `asinh`'s,
`Mathri.Asinh.F64.CR.FastReal`).

* `acCR_mid_real`, `1 + 2^-52 ≤ a ≤ 2^25`: `X = th`, `c = RN(tl/th)` from `th + tl` within `2^-98` of
  `t = a + √(a² - 1)`; `log(1 + ε) - ε` is at most `ε² ≤ 2^-96` for `ε = tl/th`, against
  `acosh a ≥ 2^-26`.
* `acCR_big_real`, `a ≥ 2^25`: `X = 2a`, `c = -c'` with `c' = RN(RN(1/(4a))/a)`, as
  `acosh a = log(2a) + log(1 - 1/P)`, `P = 2a·(a + √(a² - 1)) ∈ [4a² - 2, 4a²]`.
-/
module

public import Mathri.Asinh.F64.CR.FastReal
public import Mathri.Asinh.F64.AcoshCore

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **The middle range**: `log th + c` against `acosh A`. -/
theorem acCR_mid_real {A th tl c E : ℝ} (hA0 : 1 + 1 / 2 ^ 52 ≤ A) (h1 : 1 ≤ th)
    (htl : |tl| ≤ th / 2 ^ 48) (ht : |th + tl - (A + √(A ^ 2 - 1))| ≤ (A + √(A ^ 2 - 1)) / 2 ^ 98)
    (hc : |c - tl / th| ≤ 1 / 2 ^ 53 * |tl / th| + E) (hE : E ≤ 1 / 2 ^ 1000) :
    |Real.log th + c - Real.arcosh A| ≤ Real.arcosh A / 2 ^ 68 ∧ |c| ≤ Real.arcosh A / 2 ^ 20 := by
  have hL : 1 / 2 ^ 27 ≤ Real.arcosh A := le_trans (by norm_num) (arcosh_ge hA0)
  have hth : 0 < th := by linarith only [h1]
  set T := A + √(A ^ 2 - 1) with hTd
  have hq := Real.sqrt_nonneg (A ^ 2 - 1)
  have hT : 1 ≤ T := by linarith only [hA0, hq]
  have hT0 : 0 < T := by linarith only [hT]
  have hLT : Real.arcosh A = Real.log T := rfl
  set ε := tl / th with hεd
  have hε : |ε| ≤ 1 / 2 ^ 48 := by
    rw [hεd, abs_div, abs_of_pos hth, div_le_iff₀ hth]; linarith only [htl]
  have hε2 : ε ^ 2 ≤ 1 / 2 ^ 96 := by
    have := sq_abs ε ▸ pow_le_pow_left₀ (abs_nonneg ε) hε 2
    norm_num at this ⊢; exact this
  have e1 : th + tl = th * (1 + ε) := by rw [hεd]; field_simp
  have h1ε : 0 < 1 + ε := by linarith only [(abs_le.1 hε).1]
  have hX : 0 < th + tl := by rw [e1]; positivity
  have k1 := log_one_add_near (hε.trans (by norm_num))
  have hlogX : Real.log (th + tl) = Real.log th + Real.log (1 + ε) := by
    rw [e1, Real.log_mul hth.ne' h1ε.ne']
  have k2 : |Real.log (th + tl) - Real.log T| ≤ 2 / 2 ^ 98 := by
    set ρ := (th + tl) / T - 1 with hρd
    have hρ : |ρ| ≤ 1 / 2 ^ 98 := by
      rw [hρd, show (th + tl) / T - 1 = (th + tl - T) / T by field_simp, abs_div, abs_of_pos hT0,
        div_le_iff₀ hT0]
      linarith only [ht]
    have e2 : Real.log (th + tl) - Real.log T = Real.log (1 + ρ) := by
      rw [← Real.log_div hX.ne' hT0.ne', hρd]; ring_nf
    rw [e2]
    have k := log_one_add_near (hρ.trans (by norm_num))
    have h3 := abs_sub_abs_le_abs_sub (Real.log (1 + ρ)) ρ
    have h4 : ρ ^ 2 ≤ 1 / 2 ^ 196 := by
      have := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
      rw [sq_abs] at this; norm_num at this ⊢; linarith only [this]
    have h5 : (1 : ℝ) / 2 ^ 98 + 1001 / 1000 * (1 / 2 ^ 196) ≤ 2 / 2 ^ 98 := by norm_num
    linarith only [k, h3, hρ, h4, h5]
  have k3 : |c - ε| ≤ 1 / 2 ^ 100 := by
    have : 1 / 2 ^ 53 * |ε| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 48) := mul_le_mul_of_nonneg_left hε (by norm_num)
    have k : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 48) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [hc, this, hE, k]
  rw [hLT] at hL ⊢
  constructor
  · have e : Real.log th + c - Real.log T =
        (Real.log (th + tl) - Real.log T) - (Real.log (1 + ε) - ε) + (c - ε) := by rw [hlogX]; ring
    rw [e]
    have := abs_add_le ((Real.log (th + tl) - Real.log T) - (Real.log (1 + ε) - ε)) (c - ε)
    have := abs_sub (Real.log (th + tl) - Real.log T) (Real.log (1 + ε) - ε)
    have k : (2 : ℝ) / 2 ^ 98 + 1001 / 1000 * (1 / 2 ^ 96) + 1 / 2 ^ 100 ≤ 1 / 2 ^ 27 / 2 ^ 68 := by
      norm_num
    have k' : 1 / 2 ^ 27 / 2 ^ 68 ≤ Real.log T / 2 ^ 68 :=
      div_le_div_of_nonneg_right hL (by norm_num)
    linarith only [‹|_ + (c - ε)| ≤ _›, this, k1, k2, k3, hε2, k, k']
  · have h := abs_sub_abs_le_abs_sub c ε
    have k : (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 27 / 2 ^ 20 := by norm_num
    have k' : 1 / 2 ^ 27 / 2 ^ 20 ≤ Real.log T / 2 ^ 20 :=
      div_le_div_of_nonneg_right hL (by norm_num)
    linarith only [h, k3, hε, k, k']

/-- `acosh A = log(2A) + log(1 - 1/P)` with `1/P` within `2^-102` of `1/(4A²) ≤ 2^-52`, for
`A ≥ 2^25`. -/
private theorem acCR_big_split {A : ℝ} (hA : 2 ^ 25 ≤ A) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 / 2 ^ 51 ∧ |y - 1 / (4 * A ^ 2)| ≤ 1 / 2 ^ 102 ∧
      Real.arcosh A = Real.log (2 * A) + Real.log (1 - y) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hA2 : (2 : ℝ) ^ 50 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hA 2; norm_num at this ⊢; linarith only [this]
  set s := √(A ^ 2 - 1) with hsd
  have hs2 : s ^ 2 = A ^ 2 - 1 := Real.sq_sqrt (by nlinarith only [hA2])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsA : s ≤ A := by nlinarith only [hs2, hs0, hA0]
  have hd : (A - s) * (A + s) = 1 := by nlinarith only [hs2]
  have hAs : 0 < A + s := by linarith only [hA0, hs0]
  set P := 2 * A * (A + s) with hPd
  have hP1 : P ≤ 4 * A ^ 2 := by rw [hPd]; nlinarith only [hsA, hA0]
  have hP2 : 4 * A ^ 2 - 2 ≤ P := by
    have : A * (A - s) ≤ 1 := by nlinarith only [hd, hs0, hsA]
    rw [hPd]; nlinarith only [this]
  have hP0 : 0 < P := by positivity
  have hiP : 1 / P = (A - s) / (2 * A) := by
    field_simp; rw [hPd]; linear_combination (-2 * A) * hd
  refine ⟨1 / P, by positivity, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hP2, hA2]
  · have e : 1 / P - 1 / (4 * A ^ 2) = (4 * A ^ 2 - P) / (4 * A ^ 2 * P) := by field_simp
    rw [e, abs_div, abs_of_nonneg (by linarith only [hP1]), abs_of_pos (by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ^ 103 ≤ 4 * A ^ 2 * P := by
      have := mul_le_mul (show (4 : ℝ) * 2 ^ 50 ≤ 4 * A ^ 2 by linarith only [hA2])
        (show (2 : ℝ) ^ 51 ≤ P by linarith only [hP2, hA2]) (by norm_num) (by positivity)
      norm_num at this ⊢; linarith only [this]
    linarith only [this, hP2]
  · have e1 : A + s = 2 * A * (1 - 1 / P) := by
      rw [hiP]; field_simp; ring
    have h1P : 0 < 1 - 1 / P := by
      have : 1 / P < 1 := by rw [div_lt_one hP0]; linarith only [hP2, hA2]
      linarith only [this]
    show Real.log (A + s) = _
    rw [e1, Real.log_mul (by positivity) h1P.ne']

/-- **The large range**: `log(2A) - c` against `acosh A`, for `c` within `2^-52` of `1/(4A²)` (up to
`3·E`). -/
theorem acCR_big_real {A q c E : ℝ} (hA : 2 ^ 25 ≤ A)
    (hq : |q - 1 / 4 / A| ≤ 1 / 2 ^ 53 * |1 / 4 / A| + E)
    (hc : |c - q / A| ≤ 1 / 2 ^ 53 * |q / A| + E) (hE0 : 0 ≤ E) (hE : E ≤ 1 / 2 ^ 1000) :
    |Real.log (2 * A) + -c - Real.arcosh A| ≤ Real.arcosh A / 2 ^ 68 ∧
      |-c| ≤ Real.arcosh A / 2 ^ 20 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have hL : 1 / 2 ^ 27 ≤ Real.arcosh A :=
    le_trans (by norm_num) (arcosh_ge (le_trans (by norm_num) hA))
  have hA2 : (2 : ℝ) ^ 50 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hA 2; norm_num at this ⊢; linarith only [this]
  obtain ⟨y, hy0, hy1, hyD, hlog⟩ := acCR_big_split hA
  set D := 1 / (4 * A ^ 2) with hDd
  have hD0 : 0 < D := by positivity
  have hD : D ≤ 1 / 2 ^ 52 := by
    rw [hDd, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hA2]
  -- `log(1 - y)` against `-D`
  have hLy : |Real.log (1 - y) + D| ≤ 1 / 2 ^ 100 := by
    have h1y : 0 < 1 - y := by linarith only [hy1]
    obtain ⟨lo, hi⟩ := Mathri.Real.log_bounds h1y
    have a2 : 1 - 1 / (1 - y) = -(y / (1 - y)) := by field_simp; ring
    have a3 : y / (1 - y) ≤ y + 2 * y ^ 2 := by
      rw [div_le_iff₀ h1y]; nlinarith only [hy0, hy1]
    have a4 : 2 * y ^ 2 ≤ 2 / 2 ^ 102 := by
      have := pow_le_pow_left₀ hy0 hy1 2; norm_num at this ⊢; linarith only [this]
    rw [a2] at lo
    obtain ⟨d1, d2⟩ := abs_le.1 hyD
    rw [abs_le]; constructor <;> linarith only [lo, hi, a3, a4, d1, d2]
  -- `c` against `D`
  have h4 : 1 / 4 / A / A = D := by rw [hDd]; field_simp
  have hqA : |q / A - D| ≤ 1 / 2 ^ 53 * D + E / A := by
    have e0 : q / A - D = (q - 1 / 4 / A) / A := by rw [← h4]; ring
    rw [e0, abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
    have e : (1 / 2 ^ 53 * D + E / A) * A = 1 / 2 ^ 53 * |1 / 4 / A| + E := by
      rw [abs_of_pos (by positivity), ← h4]; field_simp
    rw [e]; exact hq
  have hEA : E / A ≤ E := div_le_self hE0 (by linarith only [hA])
  have hcD : |c - D| ≤ 3 / 2 ^ 104 + 3 * E := by
    have k1 := abs_sub_abs_le_abs_sub (q / A) D
    have k2 : |q / A| ≤ 2 * D + E := by linarith only [k1, hqA, hEA, hD0, abs_of_pos hD0]
    have : 1 / 2 ^ 53 * |q / A| ≤ 1 / 2 ^ 53 * (2 * D + E) :=
      mul_le_mul_of_nonneg_left k2 (by norm_num)
    have e : c - D = (c - q / A) + (q / A - D) := by ring
    rw [e]
    have := abs_add_le (c - q / A) (q / A - D)
    have k3 : 1 / 2 ^ 53 * D ≤ 1 / 2 ^ 105 := by
      have := mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53); norm_num at this ⊢
      linarith only [this]
    linarith only [‹|c - q / A + (q / A - D)| ≤ _›, hc, hqA, ‹1 / 2 ^ 53 * |q / A| ≤ _›, hEA, k3, hE0]
  rw [hlog]
  rw [hlog] at hL
  constructor
  · have e : Real.log (2 * A) + -c - (Real.log (2 * A) + Real.log (1 - y)) =
        -((c - D) + (Real.log (1 - y) + D)) := by ring
    rw [e, abs_neg]
    have := abs_add_le (c - D) (Real.log (1 - y) + D)
    have k : (3 : ℝ) / 2 ^ 104 + 3 * (1 / 2 ^ 1000) + 1 / 2 ^ 100 ≤ 1 / 2 ^ 27 / 2 ^ 68 := by norm_num
    have k' : 1 / 2 ^ 27 / 2 ^ 68 ≤ (Real.log (2 * A) + Real.log (1 - y)) / 2 ^ 68 :=
      div_le_div_of_nonneg_right hL (by norm_num)
    linarith only [this, hcD, hLy, hE, k, k']
  · rw [abs_neg]
    have h := abs_sub_abs_le_abs_sub c D
    have k : (1 : ℝ) / 2 ^ 52 + 3 / 2 ^ 104 + 3 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 27 / 2 ^ 20 := by norm_num
    have k' : 1 / 2 ^ 27 / 2 ^ 20 ≤ (Real.log (2 * A) + Real.log (1 - y)) / 2 ^ 20 :=
      div_le_div_of_nonneg_right hL (by norm_num)
    linarith only [h, hcD, hD, hE, k, k', abs_of_pos hD0]

end Mathri.Asinh
