/-
Error lemmas of the accurate path of the binary64 `log1p_cr`, on real numbers:

* `lp_S_comb`: the kernel's `2^-123` and `V`'s `2^-142` together, `S1 - S2` within `2^-122·L·2^256` of
  `L·2^256` (as `atanh_cr`'s);
* `lp_N_comb`: for `x < 0`, the two runs of the kernel on `u = (1 + a)/(1 - a)` and on `1 + a`,
  with `L = Lu - Lp ≥ Lp`: their difference within `6·2^-123·L·2^256` of `L·2^256`;
* `lpTo_err`: `T' = ⌊D·⌊log 2·2^256⌋/2^256⌋` within `(2^-120 + 2^-180)·Y·2^256` of `Y·2^256`, from
  `D` within `6·2^-123·L·2^256` of `L·2^256`, `L = Y/log 2`.
-/
module

public import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log1p

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The two errors together: `S1 - S2` within `2^-122·L·2^256` of `L·2^256`. -/
theorem lp_S_comb {D lv K L : ℝ} (hK0 : 0 ≤ K)
    (h1 : |D - (K + lv) * 2 ^ 256| ≤ lv * 2 ^ 256 / 2 ^ 123) (h2 : |lv + K - L| ≤ L / 2 ^ 142) :
    |D - L * 2 ^ 256| ≤ L * 2 ^ 256 / 2 ^ 122 := by
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have hL : 0 ≤ L := by
    have := abs_nonneg (lv + K - L); linarith only [this, h2]
  have hlvL : lv ≤ L + L / 2 ^ 142 := by linarith only [b2, hK0]
  have k1 : lv * 2 ^ 256 / 2 ^ 123 ≤ (L + L / 2 ^ 142) * 2 ^ 256 / 2 ^ 123 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlvL (by positivity)) (by positivity)
  have k2 : (L + L / 2 ^ 142) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 142 * 2 ^ 256 ≤ L * 2 ^ 256 / 2 ^ 122 := by
    have : (L + L / 2 ^ 142) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 142 * 2 ^ 256 =
        L * (2 ^ 133 + 2 ^ 114 / 2 ^ 123 + 2 ^ 114) := by ring
    rw [this, show L * 2 ^ 256 / 2 ^ 122 = L * 2 ^ 134 by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) hL
  have k3 : |(lv + K - L) * 2 ^ 256| ≤ L / 2 ^ 142 * 2 ^ 256 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have e : D - L * 2 ^ 256 = (D - (K + lv) * 2 ^ 256) + (lv + K - L) * 2 ^ 256 := by ring
  rw [e]
  calc _ ≤ |D - (K + lv) * 2 ^ 256| + |(lv + K - L) * 2 ^ 256| := abs_add_le _ _
    _ ≤ lv * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 142 * 2 ^ 256 := add_le_add h1 k3
    _ ≤ (L + L / 2 ^ 142) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 142 * 2 ^ 256 := by linarith only [k1]
    _ ≤ _ := k2

/-- **The difference of two runs**: `Du - Dp` within `6·2^-123·L·2^256` of `L·2^256`,
`L = Lu - Lp`, when `Lp ≤ L`. -/
theorem lp_N_comb {Du Dp Lu Lp : ℝ} (hu : |Du - Lu * 2 ^ 256| ≤ Lu * 2 ^ 256 / 2 ^ 122)
    (hp : |Dp - Lp * 2 ^ 256| ≤ Lp * 2 ^ 256 / 2 ^ 122) (h1 : Lp ≤ Lu - Lp) :
    |(Du - Dp) - (Lu - Lp) * 2 ^ 256| ≤ 6 * (Lu - Lp) * 2 ^ 256 / 2 ^ 123 := by
  have e : (Du - Dp) - (Lu - Lp) * 2 ^ 256 = (Du - Lu * 2 ^ 256) - (Dp - Lp * 2 ^ 256) := by ring
  rw [e]
  have k := abs_sub (Du - Lu * 2 ^ 256) (Dp - Lp * 2 ^ 256)
  have k2 : Lu * 2 ^ 256 / 2 ^ 122 + Lp * 2 ^ 256 / 2 ^ 122 ≤ 6 * (Lu - Lp) * 2 ^ 256 / 2 ^ 123 := by
    have : 6 * (Lu - Lp) * 2 ^ 256 / 2 ^ 123 - (Lu * 2 ^ 256 / 2 ^ 122 + Lp * 2 ^ 256 / 2 ^ 122) =
        2 ^ 135 * (Lu - 2 * Lp) := by ring
    have : 0 ≤ 2 ^ 135 * (Lu - 2 * Lp) := mul_nonneg (by norm_num) (by linarith only [h1])
    linarith
  exact k.trans ((add_le_add hu hp).trans k2)

/-- **`T'` against `Y·2^256`**, from `D` within `6·2^-123·L·2^256` of `L·2^256`, `L = Y/log 2`. -/
theorem lpTo_err {S1 S2 : ℕ} {Y : ℝ} (hY : 1 / 2 ^ 27 ≤ Y)
    (hD : |(S1 : ℝ) - S2 - Y / Real.log 2 * 2 ^ 256| ≤ 6 * (Y / Real.log 2) * 2 ^ 256 / 2 ^ 123) :
    S2 ≤ S1 ∧ |(((S1 - S2) * Mathri.Real.ln2N256 / 2 ^ 256 : ℕ) : ℝ) - Y * 2 ^ 256| ≤
      Y * 2 ^ 256 / 2 ^ 120 + Y * 2 ^ 256 / 2 ^ 180 := by
  have hL0 := Mathri.Real.log2_pos
  have hLg := Mathri.Real.log2_gt
  set L := Y / Real.log 2 with hLd
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hLY : L * Real.log 2 = Y := by rw [hLd]; field_simp
  have hL : 0 < L := by rw [hLd]; positivity
  have hL3 : L ≤ 2 * Y := by
    rw [hLd, div_le_iff₀ hL0]; nlinarith only [hLg, hY0]
  -- `S2 ≤ S1`
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  have hS : (S2 : ℝ) ≤ S1 := by
    have : 6 * L * 2 ^ 256 / 2 ^ 123 ≤ L * 2 ^ 256 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hL]
    linarith only [d1, this]
  have hS' : S2 ≤ S1 := by exact_mod_cast hS
  refine ⟨hS', ?_⟩
  set D := S1 - S2 with hDd
  have hDr : (D : ℝ) = S1 - S2 := by rw [hDd, Nat.cast_sub hS']
  set C := Mathri.Real.ln2N256 with hCd
  obtain ⟨c1, c2⟩ := Mathri.Real.ln2_256
  rw [← hCd] at c1 c2
  -- the floor
  have hT : |((D * C / 2 ^ 256 : ℕ) : ℝ) - D * C / 2 ^ 256| ≤ 1 := by
    have h1 : D * C / 2 ^ 256 * 2 ^ 256 ≤ D * C := Nat.div_mul_le_self _ _
    have h2 : D * C < D * C / 2 ^ 256 * 2 ^ 256 + 2 ^ 256 :=
      Nat.lt_div_mul_add (show 0 < 2 ^ 256 by positivity)
    have h1' : ((D * C / 2 ^ 256 : ℕ) : ℝ) * 2 ^ 256 ≤ (D : ℝ) * C := by exact_mod_cast h1
    have h2' : (D : ℝ) * C < ((D * C / 2 ^ 256 : ℕ) : ℝ) * 2 ^ 256 + 2 ^ 256 := by exact_mod_cast h2
    have a : ((D * C / 2 ^ 256 : ℕ) : ℝ) ≤ D * C / 2 ^ 256 := (le_div_iff₀ (by positivity)).2 h1'
    have b : (D : ℝ) * C / 2 ^ 256 < ((D * C / 2 ^ 256 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]; linarith only [h2']
    rw [abs_le]; constructor <;> linarith only [a, b]
  -- the kernel's error times `C/2^256`
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have p1 : |((D : ℝ) - L * 2 ^ 256) * C / 2 ^ 256| ≤ 6 * Y * 2 ^ 256 / 2 ^ 123 := by
    rw [abs_div, abs_mul, abs_of_nonneg hC0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256), hDr]
    have k := mul_le_mul hD c1 hC0 (by positivity)
    have e : 6 * L * 2 ^ 256 / 2 ^ 123 * (Real.log 2 * 2 ^ 256) / 2 ^ 256 =
        6 * Y * 2 ^ 256 / 2 ^ 123 := by
      rw [← hLY]; ring
    rw [← e]
    exact div_le_div_of_nonneg_right k (by positivity)
  -- `C` against `log 2·2^256`
  have p2 : |L * 2 ^ 256 * C / 2 ^ 256 - Y * 2 ^ 256| ≤ 2 * L := by
    have e : L * 2 ^ 256 * C / 2 ^ 256 - Y * 2 ^ 256 = L * (C - Real.log 2 * 2 ^ 256) := by
      rw [← hLY]; ring
    rw [e, abs_mul, abs_of_pos hL]
    have : |(C : ℝ) - Real.log 2 * 2 ^ 256| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [c1, c2]
    have := mul_le_mul_of_nonneg_left this hL.le
    linarith only [this]
  have e : ((D * C / 2 ^ 256 : ℕ) : ℝ) - Y * 2 ^ 256 =
      (((D * C / 2 ^ 256 : ℕ) : ℝ) - D * C / 2 ^ 256) + ((D : ℝ) - L * 2 ^ 256) * C / 2 ^ 256 +
        (L * 2 ^ 256 * C / 2 ^ 256 - Y * 2 ^ 256) := by ring
  rw [e]
  have h3 := abs_add_three (((D * C / 2 ^ 256 : ℕ) : ℝ) - D * C / 2 ^ 256)
    (((D : ℝ) - L * 2 ^ 256) * C / 2 ^ 256) (L * 2 ^ 256 * C / 2 ^ 256 - Y * 2 ^ 256)
  have hs : 6 * Y * 2 ^ 256 / 2 ^ 123 + 1 + 4 * Y ≤ Y * 2 ^ 256 / 2 ^ 120 := by
    have : (1 : ℝ) ≤ Y * 2 ^ 27 := by
      have := mul_le_mul_of_nonneg_right hY (by positivity : (0 : ℝ) ≤ 2 ^ 27)
      norm_num at this ⊢; linarith only [this]
    have e1 : Y * 2 ^ 256 / 2 ^ 120 - 6 * Y * 2 ^ 256 / 2 ^ 123 = Y * 2 ^ 27 * 2 ^ 107 := by ring
    nlinarith only [this, e1, hY0]
  have : 0 ≤ Y * 2 ^ 256 / 2 ^ 180 := by positivity
  linarith only [h3, hT, p1, p2, hL3, hs, this]

end Mathri.Log1p
