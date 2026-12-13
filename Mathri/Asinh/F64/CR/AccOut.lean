/-
`T' = ⌊(S1 - S2)·C/2^257⌋` in the accurate path of the binary64 `asinh_cr` (`asTo_err`): from
`S1 - S2` within `2^-122·L·2^256` of `L·2^256`, `L = 2·Y/log 2`, `T'` is within
`(2^-120 + 2^-180)·Y·2^256` of `Y·2^256`. The kernel's error shrinks by `C/2^257 ≤ log 2/2`; the
floor and `C` (`Mathri.Real.ln2_256`, within two units) add at most `1 + L` units.
-/
module

public import Mathri.Real.Exp2
public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **`T'` against `Y·2^256`**. -/
theorem asTo_err {S1 S2 : ℕ} {Y : ℝ} (hY : 1 / 2 ^ 27 ≤ Y)
    (hD : |(S1 : ℝ) - S2 - 2 * Y / Real.log 2 * 2 ^ 256| ≤ 2 * Y / Real.log 2 * 2 ^ 256 / 2 ^ 122) :
    S2 ≤ S1 ∧ |(((S1 - S2) * Mathri.Real.ln2N256 / 2 ^ 257 : ℕ) : ℝ) - Y * 2 ^ 256| ≤
      Y * 2 ^ 256 / 2 ^ 120 + Y * 2 ^ 256 / 2 ^ 180 := by
  have hL0 := Mathri.Real.log2_pos
  have hLg := Mathri.Real.log2_gt
  set L := 2 * Y / Real.log 2 with hLd
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hLY : L * Real.log 2 = 2 * Y := by rw [hLd]; field_simp
  have hL : 0 < L := by rw [hLd]; positivity
  have hL3 : L ≤ 3 * Y := by
    rw [hLd, div_le_iff₀ hL0]; nlinarith only [hLg, hY0]
  -- `S2 ≤ S1`
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  have hS : (S2 : ℝ) ≤ S1 := by
    have : L * 2 ^ 256 / 2 ^ 122 ≤ L * 2 ^ 256 := div_le_self (by positivity) (by norm_num)
    linarith only [d1, this]
  have hS' : S2 ≤ S1 := by exact_mod_cast hS
  refine ⟨hS', ?_⟩
  set D := S1 - S2 with hDd
  have hDr : (D : ℝ) = S1 - S2 := by rw [hDd, Nat.cast_sub hS']
  set C := Mathri.Real.ln2N256 with hCd
  obtain ⟨c1, c2⟩ := Mathri.Real.ln2_256
  rw [← hCd] at c1 c2
  -- the floor
  have hT : |((D * C / 2 ^ 257 : ℕ) : ℝ) - D * C / 2 ^ 257| ≤ 1 := by
    have h1 : D * C / 2 ^ 257 * 2 ^ 257 ≤ D * C := Nat.div_mul_le_self _ _
    have h2 : D * C < D * C / 2 ^ 257 * 2 ^ 257 + 2 ^ 257 :=
      Nat.lt_div_mul_add (show 0 < 2 ^ 257 by positivity)
    have h1' : ((D * C / 2 ^ 257 : ℕ) : ℝ) * 2 ^ 257 ≤ (D : ℝ) * C := by exact_mod_cast h1
    have h2' : (D : ℝ) * C < ((D * C / 2 ^ 257 : ℕ) : ℝ) * 2 ^ 257 + 2 ^ 257 := by exact_mod_cast h2
    have a : ((D * C / 2 ^ 257 : ℕ) : ℝ) ≤ D * C / 2 ^ 257 := (le_div_iff₀ (by positivity)).2 h1'
    have b : (D : ℝ) * C / 2 ^ 257 < ((D * C / 2 ^ 257 : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (by positivity)]; linarith only [h2']
    rw [abs_le]; constructor <;> linarith only [a, b]
  -- the kernel's error times `C/2^257`
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have p1 : |((D : ℝ) - L * 2 ^ 256) * C / 2 ^ 257| ≤ Y * 2 ^ 256 / 2 ^ 122 := by
    rw [abs_div, abs_mul, abs_of_nonneg hC0, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 257), hDr]
    have k := mul_le_mul hD c1 hC0 (by positivity)
    have e : L * 2 ^ 256 / 2 ^ 122 * (Real.log 2 * 2 ^ 256) / 2 ^ 257 = Y * 2 ^ 256 / 2 ^ 122 := by
      rw [show L * 2 ^ 256 / 2 ^ 122 * (Real.log 2 * 2 ^ 256) / 2 ^ 257 =
        L * Real.log 2 * 2 ^ 256 / 2 ^ 122 / 2 by ring, hLY]; ring
    rw [← e]
    exact div_le_div_of_nonneg_right k (by positivity)
  -- `C` against `log 2·2^256`
  have p2 : |L * 2 ^ 256 * C / 2 ^ 257 - Y * 2 ^ 256| ≤ L := by
    have e : L * 2 ^ 256 * C / 2 ^ 257 - Y * 2 ^ 256 = L / 2 * (C - Real.log 2 * 2 ^ 256) := by
      rw [show Y * 2 ^ 256 = L * Real.log 2 / 2 * 2 ^ 256 by rw [hLY]; ring]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < L / 2)]
    have : |(C : ℝ) - Real.log 2 * 2 ^ 256| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [c1, c2]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ L / 2)
    linarith only [this]
  have e : ((D * C / 2 ^ 257 : ℕ) : ℝ) - Y * 2 ^ 256 =
      (((D * C / 2 ^ 257 : ℕ) : ℝ) - D * C / 2 ^ 257) + ((D : ℝ) - L * 2 ^ 256) * C / 2 ^ 257 +
        (L * 2 ^ 256 * C / 2 ^ 257 - Y * 2 ^ 256) := by ring
  rw [e]
  have h3 := abs_add_three (((D * C / 2 ^ 257 : ℕ) : ℝ) - D * C / 2 ^ 257)
    (((D : ℝ) - L * 2 ^ 256) * C / 2 ^ 257) (L * 2 ^ 256 * C / 2 ^ 257 - Y * 2 ^ 256)
  have hs : Y * 2 ^ 256 / 2 ^ 122 + 1 + 3 * Y ≤ Y * 2 ^ 256 / 2 ^ 120 := by
    have : (1 : ℝ) ≤ Y * 2 ^ 27 := by
      have := mul_le_mul_of_nonneg_right hY (by positivity : (0 : ℝ) ≤ 2 ^ 27)
      norm_num at this ⊢; linarith only [this]
    have e1 : Y * 2 ^ 256 / 2 ^ 120 - Y * 2 ^ 256 / 2 ^ 122 = Y * 2 ^ 27 * (3 * 2 ^ 107) := by ring
    nlinarith only [this, e1, hY0]
  have : 0 ≤ Y * 2 ^ 256 / 2 ^ 180 := by positivity
  linarith only [h3, hT, p1, p2, hL3, hs, this]

end Mathri.Asinh
