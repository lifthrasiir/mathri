/-
Facts about `2^x` used by the base-2 exponentials: `log 2` to `2^-127` (from FloatLib's series,
`ln2Fixed_spec`), `2^x` as `exp (x·log 2)` and its laws, the exponential's Taylor polynomial of
degree 5 with its remainder, and the enclosure of `2^(j/N)` from rational bounds on its `N`-th power.
-/
module

public import FloatLib.Numerics.Enclosure.Constants.Proof

@[expose] public section

namespace Mathri.Real

set_option linter.constructorNameAsVariable false

/-- A lower bound of `log 2`: `⌊log 2·2^128⌋` (or one below) over `2^128`. -/
def ln2Lo : ℚ := 235865763225513294137944142764154484399 / 2 ^ 128

/-- An upper bound of `log 2`, `2^-127` above `ln2Lo`. -/
def ln2Hi : ℚ := 235865763225513294137944142764154484401 / 2 ^ 128

private theorem ln2Fixed_128 :
    FloatLib.Numerics.Enclosure.Constants.ln2Fixed 128 = 235865763225513294137944142764154484399 := by
  decide +kernel

theorem ln2_mem : (ln2Lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ln2Hi := by
  obtain ⟨h1, h2⟩ := FloatLib.Numerics.Enclosure.Constants.ln2Fixed_spec 128
  rw [ln2Fixed_128] at h1 h2
  push_cast at h1 h2
  constructor
  · unfold ln2Lo; push_cast
    rw [div_le_iff₀ (by positivity)]; linarith
  · unfold ln2Hi; push_cast
    rw [le_div_iff₀ (by positivity)]; linarith

/-- `⌊log 2·2^256⌋` or one below. -/
def ln2N256 : ℕ := 80260960185991308862233904206310070533990667611589946606122867505419956976171

/-- `log 2` to 256 bits: `ln2N256 ≤ log 2·2^256 < ln2N256 + 2`. -/
theorem ln2_256 : (ln2N256 : ℝ) ≤ Real.log 2 * 2 ^ 256 ∧ Real.log 2 * 2 ^ 256 < ln2N256 + 2 := by
  have h : FloatLib.Numerics.Enclosure.Constants.ln2Fixed 256 = ln2N256 := by decide +kernel
  have := FloatLib.Numerics.Enclosure.Constants.ln2Fixed_spec 256
  rw [h] at this; exact this

/-- `2^x = exp (x·log 2)`. -/
theorem two_rpow_eq (x : ℝ) : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm]

theorem two_rpow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x

theorem two_rpow_add (x y : ℝ) : (2 : ℝ) ^ (x + y) = 2 ^ x * 2 ^ y :=
  Real.rpow_add (by norm_num) x y

theorem two_rpow_int (n : ℤ) : (2 : ℝ) ^ (n : ℝ) = 2 ^ n := Real.rpow_intCast 2 n

/-- `2^x` is increasing. -/
theorem two_rpow_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem two_rpow_lt {x y : ℝ} (h : x < y) : (2 : ℝ) ^ x < 2 ^ y :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h

/-- The exponential against its Taylor polynomial of degree 5. -/
theorem exp_taylor5 {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)| ≤
      |t| ^ 6 * (7 / 4320) := by
  have h := Real.exp_bound ht (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  convert h using 2

/-- `2^(j/N)` lies between positive `lo` and `hi` when `lo^N ≤ 2^j ≤ hi^N`. -/
theorem two_rpow_div_mem {j N : ℕ} (hN : 0 < N) {lo hi : ℝ} (hhi : 0 ≤ hi)
    (h1 : lo ^ N ≤ 2 ^ j) (h2 : (2 : ℝ) ^ j ≤ hi ^ N) :
    lo ≤ (2 : ℝ) ^ ((j : ℝ) / N) ∧ (2 : ℝ) ^ ((j : ℝ) / N) ≤ hi := by
  have hp : ((2 : ℝ) ^ ((j : ℝ) / N)) ^ N = 2 ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast]
  have ha := (two_rpow_pos ((j : ℝ) / N)).le
  have hN' : N ≠ 0 := Nat.pos_iff_ne_zero.1 hN
  constructor
  · by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h ha hN'
    linarith
  · by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hhi hN'
    linarith

end Mathri.Real
