/-
Facts about `arsinh` behind the binary64 `asinh` (`Mathri.Asinh.F64.Fn`), on real numbers: each
branch's result `v`, before the last rounding, is within `arsinh a/2^54`, or `x` within
`|arsinh x|/2^53` on the tiny inputs.

* `asinh_tiny_real`: `|x - arsinh x| ≤ |arsinh x|/2^53` for `|x| ≤ 2^-26`;
* `asinh_mid_real`: `v` near `log(th + tl)`, `th + tl` near `a + √(1 + a²)`, `a ≥ 2^-26`;
* `asinh_big_real`: `v` near `log a + LH`, `a ≥ 2^25`: `arsinh a - log(2a) ≤ 1/(4a²)`.
-/
module

public import Mathri.Real.Sinh
public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000

/-- `|log a - log b| ≤ e` when `a - b` is within `e` relatively to both. -/
theorem abs_log_sub_le' {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : |a - b| ≤ e * a)
    (h2 : |a - b| ≤ e * b) : |Real.log a - Real.log b| ≤ e := by
  have k1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have k2 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at k1
  rw [Real.log_div hb.ne' ha.ne'] at k2
  have e1 : a / b - 1 ≤ e := by
    rw [div_sub_one hb.ne', div_le_iff₀ hb]; exact (le_abs_self _).trans h2
  have e2 : b / a - 1 ≤ e := by
    rw [div_sub_one ha.ne', div_le_iff₀ ha, abs_sub_comm] at *
    exact (le_abs_self _).trans h1
  rw [abs_le]; constructor <;> linarith only [k1, k2, e1, e2]

/-- **Tiny inputs**: `x` is within `|arsinh x|/2^53` of `arsinh x`. -/
theorem asinh_tiny_real {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 26) :
    |x - Real.arsinh x| ≤ |Real.arsinh x| / 2 ^ 53 := by
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 ^ 26 → |v - Real.arsinh v| ≤ |Real.arsinh v| / 2 ^ 53 := by
    intro v hv0 hv1
    set b := Real.arsinh v with hbd
    have hb0 : 0 ≤ b := Real.arsinh_nonneg_iff.2 hv0
    have hsb : Real.sinh b = v := Real.sinh_arsinh v
    have hbv : b ≤ v := by rw [← hsb]; exact Real.self_le_sinh_iff.2 hb0
    have hb1 : b ≤ 1 / 2 ^ 26 := hbv.trans hv1
    have k := Mathri.Real.sinh_taylor9 hb0 (hb1.trans (by norm_num))
    rw [hsb] at k
    have hb2 : b ^ 2 ≤ 1 / 2 ^ 52 := by
      have := pow_le_pow_left₀ hb0 hb1 2; rw [div_pow, ← pow_mul] at this; norm_num at this ⊢
      exact this
    have p3 : b ^ 3 ≤ b / 2 ^ 52 := by
      rw [show b ^ 3 = b * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb0; linarith only [this]
    have hb3 : 0 ≤ b ^ 3 := by positivity
    have p5 : b ^ 5 ≤ b ^ 3 := by
      rw [show b ^ 5 = b ^ 3 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb3; linarith only [this, hb3]
    have hb5 : 0 ≤ b ^ 5 := by positivity
    have p7 : b ^ 7 ≤ b ^ 5 := by
      rw [show b ^ 7 = b ^ 5 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb5; linarith only [this, hb5]
    have hb7 : 0 ≤ b ^ 7 := by positivity
    have p9 : b ^ 9 ≤ b ^ 7 := by
      rw [show b ^ 9 = b ^ 7 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb7; linarith only [this, hb7]
    have hb9 : 0 ≤ b ^ 9 := by positivity
    have p11 : b ^ 11 ≤ b ^ 9 := by
      rw [show b ^ 11 = b ^ 9 * b ^ 2 by ring]
      have := mul_le_mul_of_nonneg_left hb2 hb9; linarith only [this, hb9]
    have hvb : v - b ≤ b / 2 ^ 54 := by
      have := (abs_le.1 k).2; linarith only [this, p3, p5, p7, p9, p11, hb3]
    rw [abs_of_nonneg hb0, abs_of_nonneg (by linarith only [hbv])]
    linarith only [hvb, hb0]
  rcases le_total 0 x with h0 | h0
  · exact key x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have := key (-x) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at hx)
    rwa [Real.arsinh_neg, abs_neg, show -x - -Real.arsinh x = -(x - Real.arsinh x) by ring,
      abs_neg] at this

/-- `arsinh a ≥ 2^-27` from `a = 2^-26` up. -/
theorem arsinh_ge {a : ℝ} (ha : 1 / 2 ^ 26 ≤ a) : 1 / 2 ^ 27 ≤ Real.arsinh a := by
  have hq : 1 ≤ √(1 + a ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg a])
  have hT : 1 + 1 / 2 ^ 26 ≤ a + √(1 + a ^ 2) := by linarith only [ha, hq]
  have hT0 : 0 < a + √(1 + a ^ 2) := by linarith only [hT]
  have k := (Mathri.Real.log_bounds hT0).1
  have : 1 / (a + √(1 + a ^ 2)) ≤ 1 / (1 + 1 / 2 ^ 26) :=
    one_div_le_one_div_of_le (by norm_num) hT
  rw [Real.arsinh]
  have e : (1 : ℝ) / 2 ^ 27 ≤ 1 - 1 / (1 + 1 / 2 ^ 26) := by norm_num
  linarith only [k, this, e]

/-- **The middle branch**: `log(th + tl)` for `th + tl ≈ a + √(1 + a²)`. -/
theorem asinh_mid_real {A th tl v : ℝ} (hA0 : 1 / 2 ^ 26 ≤ A) (hth1 : 1 ≤ th)
    (htl : |tl| ≤ th / 2 ^ 48) (ht : |th + tl - (A + √(1 + A ^ 2))| ≤ (A + √(1 + A ^ 2)) / 2 ^ 98)
    (hv : |v - Real.log (th + tl)| ≤
      Real.log th * (57 / 50) / 2 ^ 55 + |tl / th| / 2 ^ 46 + 1 / 2 ^ 999) :
    |v - Real.arsinh A| ≤ Real.arsinh A / 2 ^ 54 := by
  have hL := arsinh_ge hA0
  set T := A + √(1 + A ^ 2) with hTd
  have hq : 1 ≤ √(1 + A ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg A])
  have hT : 1 ≤ T := by linarith only [hA0, hq]
  have hLT : Real.arsinh A = Real.log T := rfl
  rw [hLT] at hL ⊢
  set X := th + tl with hXd
  obtain ⟨x1, x2⟩ := abs_le.1 ht
  have hX : 0 < X := by linarith only [x1, hT]
  have kX : |Real.log X - Real.log T| ≤ 1 / 2 ^ 97 := by
    refine abs_log_sub_le' hX (by linarith only [hT]) ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      linarith only [x1, x2, hT]
  have hth0 : 0 < th := by linarith only [hth1]
  obtain ⟨l1, l2⟩ := abs_le.1 htl
  have hε : |tl / th| ≤ 1 / 2 ^ 48 := by
    rw [abs_div, abs_of_pos hth0, div_le_iff₀ hth0]; linarith only [htl]
  have kth : Real.log th - Real.log X ≤ 1 / 2 ^ 47 := by
    have k := Real.log_le_sub_one_of_pos (div_pos hth0 hX)
    rw [Real.log_div hth0.ne' hX.ne'] at k
    have : th / X - 1 ≤ 1 / 2 ^ 47 := by
      rw [div_sub_one hX.ne', div_le_iff₀ hX]; linarith only [l1, hX, hth1]
    linarith only [k, this]
  have hl0 : 0 ≤ Real.log th := Real.log_nonneg hth1
  obtain ⟨k1, k2⟩ := abs_le.1 kX
  have hlth : Real.log th ≤ (1 + 1 / 2 ^ 19) * Real.log T := by linarith only [kth, k2, hL]
  have := abs_add_le (v - Real.log X) (Real.log X - Real.log T)
  rw [sub_add_sub_cancel] at this
  linarith only [this, hv, kX, hε, hlth, hL]

/-- **The large branch**: `log a + LH` for `a ≥ 2^25`. -/
theorem asinh_big_real {A v LH : ℝ} (hA : 2 ^ 25 ≤ A) (hLH : |LH - Real.log 2| ≤ 1 / 2 ^ 54)
    (hLH0 : 0 ≤ LH) (hLH1 : LH ≤ 7 / 10)
    (hv : |v - (Real.log A + LH)| ≤ |Real.log A| * (57 / 50) / 2 ^ 55 + 101 / 100 / 2 ^ 52 * |LH| +
      1 / 2 ^ 1000) :
    |v - Real.arsinh A| ≤ Real.arsinh A / 2 ^ 54 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  set q := √(1 + A ^ 2) with hqd
  have hqS : q ^ 2 = 1 + A ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqA : A ≤ q := by nlinarith only [hqS, hq0, hA0]
  have hT : 0 < A + q := by linarith only [hA0, hq0]
  have hLT : Real.arsinh A = Real.log (A + q) := rfl
  -- `0 ≤ log(A + q) - log(2A) ≤ 1/(4A²)`
  have e2 : Real.log (2 * A) = Real.log 2 + Real.log A := Real.log_mul (by norm_num) hA0.ne'
  have d0 : Real.log (2 * A) ≤ Real.log (A + q) := Real.log_le_log (by positivity) (by linarith only [hqA])
  have d1 : Real.log (A + q) - Real.log (2 * A) ≤ 1 / 2 ^ 52 := by
    have k := Real.log_le_sub_one_of_pos (div_pos hT (by positivity : (0 : ℝ) < 2 * A))
    rw [Real.log_div hT.ne' (by positivity)] at k
    have : (A + q) / (2 * A) - 1 ≤ 1 / 2 ^ 52 := by
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      -- `q - A = 1/(q + A) ≤ 1/(2A)`
      have h1 : (q - A) * (q + A) = 1 := by nlinarith only [hqS]
      have h2 : (q - A) * (2 * A) ≤ 1 := by nlinarith only [h1, hqA, hq0, hA0]
      have h3 : (1 : ℝ) ≤ 1 / 2 ^ 52 * (2 * A) * (2 * A) := by nlinarith only [hA]
      nlinarith only [h2, h3, hA0, hqA]
    linarith only [k, this]
  -- `log A ≥ 25·log 2 > 17`
  have hlA : 17 ≤ Real.log A := by
    have := Real.log_le_log (by positivity) hA
    rw [Real.log_pow] at this; push_cast at this
    linarith only [this, Mathri.Real.log2_gt]
  rw [hLT]
  rw [abs_of_nonneg (show 0 ≤ Real.log A by linarith only [hlA]), abs_of_nonneg hLH0] at hv
  obtain ⟨g1, g2⟩ := abs_le.1 hLH
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  rw [abs_le]; constructor <;> linarith only [v1, v2, g1, g2, d0, d1, e2, hlA, hLH1, hLH0]

end Mathri.Asinh
