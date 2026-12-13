/-
Real facts behind the binary64 `atan`, `asin` and `acos` proofs:

* `sp64_atan_tiny`, `sp64_asin_tiny`: below `2^-27` (`2^-26`), `x` is within `2^-53` relative of
  `arctan x` (`arcsin x`);
* `sp64_asin_small`: `|arcsin x| ≤ 2|x|` for small `x`;
* `sp64_atan_big`: from `2^54` up, `arctan a` is within `2^-54` of `π/2`;
* `sp64_sqrt_rel`, `sp64_divA_rel`, `sp64_divS_rel`: relative errors through `√`, `a/s`, `s/a`;
* `sp64_ker_rel`: the core's `2^-56` around `arctan Q`, with `Q` within `2^-62` relative of `r`,
  is `2^-55` around `arctan r`.
-/
module

public import Mathri.Real.Atan
public import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atan

open _root_.Real

/-- Below `2^-27`, `x` is within `2^-53` relative of `arctan x`. -/
theorem sp64_atan_tiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 27) : |x - arctan x| ≤ |arctan x| / 2 ^ 53 := by
  have hs : x ^ 2 ≤ 1 / 2 ^ 54 := by
    rw [← sq_abs]
    calc |x| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h 2
      _ = 1 / 2 ^ 54 := by norm_num
  have hx1 : |x| < 1 := h.trans_lt (by norm_num)
  have he := Mathri.Real.atan_series_err hx1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, pow_one, Nat.cast_zero, mul_zero, zero_add,
    div_one] at he
  have hs1 : 0 < 1 - x ^ 2 := by linarith only [hs]
  have he' : |arctan x - x| * (1 - x ^ 2) ≤ |x| * x ^ 2 := by rwa [le_div_iff₀ hs1] at he
  have h1 : |x| * x ^ 2 ≤ |x| * (1 / 2 ^ 54) := mul_le_mul_of_nonneg_left hs (abs_nonneg x)
  have h2 : |arctan x - x| * (1 - 1 / 2 ^ 54) ≤ |arctan x - x| * (1 - x ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) (abs_nonneg _)
  have h3 : |x| - |arctan x - x| ≤ |arctan x| := by
    have := abs_sub_abs_le_abs_sub x (arctan x)
    rw [abs_sub_comm] at this; linarith only [this]
  rw [abs_sub_comm]
  linarith only [he', h1, h2, h3, abs_nonneg (arctan x - x), abs_nonneg (arctan x)]

/-- `|arcsin x - x|`, for `0 ≤ x ≤ 2^-26`. -/
private theorem sp64_asin_tiny_nonneg {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2 ^ 26) :
    |x - arcsin x| ≤ arcsin x / 2 ^ 53 := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  obtain ⟨y, hy⟩ : ∃ y, y = arcsin x := ⟨_, rfl⟩
  rw [← hy]
  have hx1 : x < 1 := h.trans_lt (by norm_num)
  have hy0 : 0 < y := by rw [hy]; exact arcsin_pos.2 hx
  have hsin : sin y = x := by rw [hy]; exact sin_arcsin (by linarith only [h0]) hx1.le
  have hxy : x ≤ y := hsin ▸ sin_le hy0.le
  have hc := sin_gt_sub_cube hy0
  rw [hsin] at hc
  -- `y ≤ x/√(1 - x²)` and `√(1 - x²) ≥ 1 - 2^-52`
  have hsq : 1 - 1 / 2 ^ 52 ≤ √(1 - x ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith)]
    have : x ^ 2 ≤ 1 / 2 ^ 52 := by
      calc x ^ 2 ≤ (1 / 2 ^ 26) ^ 2 := pow_le_pow_left₀ h0 h 2
        _ = 1 / 2 ^ 52 := by norm_num
    nlinarith
  have hyle : y ≤ x / √(1 - x ^ 2) := by
    rw [hy, Mathri.Real.arcsin_eq_atan_div h0 hx1]
    exact arctan_le_self (div_nonneg h0 (Real.sqrt_nonneg _))
  have hy2 : y ≤ 1 / 2 ^ 26 * (1 + 1 / 2 ^ 51) := by
    have e1 : x / √(1 - x ^ 2) ≤ x / (1 - 1 / 2 ^ 52) :=
      div_le_div_of_nonneg_left h0 (by norm_num) hsq
    have e2 : x / (1 - 1 / 2 ^ 52) ≤ 1 / 2 ^ 26 / (1 - 1 / 2 ^ 52) :=
      div_le_div_of_nonneg_right h (by norm_num)
    have e3 : (1 : ℝ) / 2 ^ 26 / (1 - 1 / 2 ^ 52) ≤ 1 / 2 ^ 26 * (1 + 1 / 2 ^ 51) := by norm_num
    linarith only [hyle, e1, e2, e3]
  have hyy : y ^ 2 ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 49) := by
    calc y ^ 2 ≤ (1 / 2 ^ 26 * (1 + 1 / 2 ^ 51)) ^ 2 := pow_le_pow_left₀ hy0.le hy2 2
      _ ≤ _ := by norm_num
  have h4 : y ^ 3 ≤ y * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 49)) := by
    rw [show y ^ 3 = y * y ^ 2 by ring]; exact mul_le_mul_of_nonneg_left hyy hy0.le
  rw [abs_of_nonpos (by linarith only [hxy])]
  linarith only [hc, h4, hy0]

/-- Below `2^-26`, `x` is within `2^-53` relative of `arcsin x`. -/
theorem sp64_asin_tiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 26) : |x - arcsin x| ≤ |arcsin x| / 2 ^ 53 := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg (arcsin_nonneg.2 h0)]
    exact sp64_asin_tiny_nonneg h0 (by rwa [abs_of_nonneg h0] at h)
  · have := sp64_asin_tiny_nonneg (x := -x) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at h)
    rw [arcsin_neg] at this
    have hn : arcsin x ≤ 0 := arcsin_nonpos.2 h0
    rw [abs_of_nonpos hn, show x - arcsin x = -(-x - -arcsin x) by ring, abs_neg]
    linarith only [this]

/-- `|arcsin x| ≤ 2|x|` below `2^-26`. -/
theorem sp64_asin_small {x : ℝ} (h : |x| ≤ 1 / 2 ^ 26) : |arcsin x| ≤ 2 * |x| := by
  have h1 := sp64_asin_tiny h
  have h2 := abs_sub_abs_le_abs_sub (arcsin x) x
  rw [abs_sub_comm] at h1
  linarith only [h1, h2, abs_nonneg (arcsin x), abs_nonneg x]

/-- From `2^54` up, `arctan a` is within `2^-54` below `π/2`. -/
theorem sp64_atan_big {a : ℝ} (h : 2 ^ 54 ≤ a) :
    π / 2 - 1 / 2 ^ 54 ≤ arctan a ∧ arctan a ≤ π / 2 := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) h
  have e := arctan_inv_of_pos (inv_pos.2 ha)
  rw [inv_inv] at e
  have h1 : arctan a⁻¹ ≤ a⁻¹ := arctan_le_self (inv_nonneg.2 ha.le)
  have h2 : 0 ≤ arctan a⁻¹ := arctan_nonneg.2 (inv_nonneg.2 ha.le)
  have h3 : a⁻¹ ≤ 1 / 2 ^ 54 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h
  constructor <;> linarith only [e, h1, h2, h3]

/-- `arctan` is `1`-Lipschitz on `[0, ∞)`. -/
theorem sp64_atan_lip {Q r : ℝ} (hQ : 0 ≤ Q) (hr : 0 ≤ r) : |arctan Q - arctan r| ≤ |Q - r| := by
  have hp : 0 ≤ Q * r := mul_nonneg hQ hr
  refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hp])).trans ?_
  exact div_le_self (abs_nonneg _) (by linarith only [hp])

/-! ## Relative errors -/

/-- `√` of a value `2^-65` relative from `w`, rounded `2^-65` relative, is `2^-63` relative from
`√w`. -/
theorem sp64_sqrt_rel {W w S : ℝ} (hw : 0 < w) (hW : |W - w| ≤ w / 2 ^ 65)
    (hS : |S - √W| ≤ √W / 2 ^ 65) : |S - √w| ≤ √w / 2 ^ 63 := by
  have sw := Real.sqrt_pos.2 hw
  have hW0 : 0 ≤ W := by have := (abs_le.1 hW).1; linarith only [this, hw]
  have sW := Real.sqrt_nonneg W
  have ew : √w * √w = w := Real.mul_self_sqrt hw.le
  have eW : √W * √W = W := Real.mul_self_sqrt hW0
  -- `|√W - √w|·(√W + √w) = |W - w|`
  have hd : |√W - √w| * √w ≤ w / 2 ^ 65 := by
    have e : |√W - √w| * (√W + √w) = |W - w| := by
      rw [← abs_of_nonneg (by linarith only [sW, sw] : 0 ≤ √W + √w), ← abs_mul]
      congr 1; linear_combination eW - ew
    have : |√W - √w| * √w ≤ |√W - √w| * (√W + √w) :=
      mul_le_mul_of_nonneg_left (by linarith only [sW]) (abs_nonneg _)
    linarith only [this, e, hW]
  have hd' : |√W - √w| ≤ √w / 2 ^ 65 := by
    have h := (le_div_iff₀ sw).2 hd
    have e2 : w / 2 ^ 65 / √w = √w / 2 ^ 65 := by
      field_simp; rw [Real.sq_sqrt hw.le]
    rwa [e2] at h
  have h1 := (abs_le.1 hd').2
  have h2 := abs_sub_le S (√W) (√w)
  have h3 : √W ≤ √w + √w / 2 ^ 65 := by
    have := (abs_le.1 hd').2; linarith only [this]
  linarith only [h2, hS, hd', h3, sw]

/-- `Q ≈ a/S` with `S` `2^-63` relative from `s`: `Q` is `2^-62` relative from `a/s`. -/
theorem sp64_divA_rel {a s S Q : ℝ} (ha : 0 < a) (hs : 0 < s) (hS : |S - s| ≤ s / 2 ^ 63)
    (hQ : |Q - a / S| ≤ a / S / 2 ^ 65) : |Q - a / s| ≤ a / s / 2 ^ 62 := by
  have hS0 : s * (1 - 1 / 2 ^ 63) ≤ S := by have := (abs_le.1 hS).1; linarith only [this]
  have hSp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  -- `a/S ≤ (a/s)·(1 + 2^-62)` and `|a/S - a/s| ≤ (a/S)/2^63`
  have hq : a / S ≤ a / s * (1 + 1 / 2 ^ 62) := by
    rw [div_le_iff₀ hSp]
    have e : a / s * (1 + 1 / 2 ^ 62) * S = a * (S / s) * (1 + 1 / 2 ^ 62) := by ring
    rw [e]
    have : 1 - 1 / 2 ^ 63 ≤ S / s := by rw [le_div_iff₀ hs]; linarith only [hS0]
    have h2 : a * (1 - 1 / 2 ^ 63) ≤ a * (S / s) := mul_le_mul_of_nonneg_left this ha.le
    nlinarith
  have hd : |a / S - a / s| ≤ a / S / 2 ^ 63 := by
    have e : a / S - a / s = a / S * ((s - S) / s) := by field_simp
    rw [e, abs_mul, abs_of_pos (div_pos ha hSp), abs_div, abs_of_pos hs, abs_sub_comm]
    have : |S - s| / s ≤ 1 / 2 ^ 63 := by rw [div_le_iff₀ hs]; linarith only [hS]
    have := mul_le_mul_of_nonneg_left this (div_pos ha hSp).le
    linarith only [this]
  have h2 := abs_sub_le Q (a / S) (a / s)
  have hp : 0 ≤ a / s := (div_pos ha hs).le
  linarith only [h2, hQ, hd, hq, hp]

/-- `Q ≈ S/a` with `S` `2^-63` relative from `s`: `Q` is `2^-62` relative from `s/a`. -/
theorem sp64_divS_rel {a s S Q : ℝ} (ha : 0 < a) (hs : 0 < s) (hS : |S - s| ≤ s / 2 ^ 63)
    (hQ : |Q - S / a| ≤ S / a / 2 ^ 65) : |Q - s / a| ≤ s / a / 2 ^ 62 := by
  have hd : |S / a - s / a| ≤ s / a / 2 ^ 63 := by
    rw [← sub_div, abs_div, abs_of_pos ha]
    calc |S - s| / a ≤ s / 2 ^ 63 / a := div_le_div_of_nonneg_right hS ha.le
      _ = s / a / 2 ^ 63 := by ring
  have hq : S / a ≤ s / a * (1 + 1 / 2 ^ 63) := by
    have := (abs_le.1 hd).2; linarith only [this]
  have h2 := abs_sub_le Q (S / a) (s / a)
  have hp : 0 ≤ s / a := (div_pos hs ha).le
  linarith only [h2, hQ, hd, hq, hp]

/-! ## The core around a perturbed argument -/

theorem sp64_atan_le_four_fifths {Q : ℝ} (hQ : Q ≤ 1 + 1 / 2 ^ 49) : arctan Q ≤ 4 / 5 - 1 / 2 ^ 40 := by
  have hp : π < 3.15 := lt_of_le_of_lt Mathri.Real.pi_mem96.2 (by norm_num)
  rcases le_total Q 1 with h | h
  · have := Mathri.Real.arctan_le_pi_div_four h; linarith only [this, hp]
  · have h2 := (abs_le.1 (sp64_atan_lip (Q := Q) (r := 1) (by linarith only [h]) zero_le_one)).2
    rw [arctan_one, abs_of_nonneg (sub_nonneg.2 h)] at h2
    linarith only [h2, hp, hQ]

/-- **The core around `r`**: `S` within `2^-56` relative of `arctan Q`, `Q ≤ 1 + 2^-50` within
`2^-62` relative of `r > 0`, is within `2^-55` relative of `arctan r ≤ 4/5`. -/
theorem sp64_ker_rel {Q r S : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 + 1 / 2 ^ 50) (hr : 0 < r)
    (hQr : |Q - r| ≤ r / 2 ^ 62) (hS : |S - arctan Q| ≤ arctan Q / 2 ^ 56) :
    |S - arctan r| ≤ arctan r / 2 ^ 55 ∧ 0 ≤ arctan r ∧ arctan r ≤ 4 / 5 := by
  have hr2 : r ≤ 2 := by have := (abs_le.1 hQr).1; linarith only [this, hQ1]
  have hT0 : 0 ≤ arctan r := arctan_nonneg.2 hr.le
  have hT : r / 5 ≤ arctan r := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hr.le)
    apply div_le_div_of_nonneg_left hr.le (by positivity)
    nlinarith
  have hl := sp64_atan_lip hQ0 hr.le
  have hr1 : r ≤ 1 + 1 / 2 ^ 49 := by have := (abs_le.1 hQr).1; linarith only [this, hQ1, hr2]
  refine ⟨?_, hT0, ?_⟩
  · have h1 := abs_sub_le S (arctan Q) (arctan r)
    have h2 := (abs_le.1 hl).2
    linarith only [h1, h2, hl, hQr, hT, hS, hT0]
  · have := sp64_atan_le_four_fifths hr1; linarith only [this]

end Mathri.Atan
