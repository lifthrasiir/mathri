/-
How close a binary32 value can come to a nonzero multiple of π.

For each `k` a table row `(k, E, n)` says that the interval `[k·lo - δ, k·hi + δ]`, which holds
`kπ ± δ`, lies inside the binade of `2^E` and strictly between two consecutive grid points
`n·2^(E-23)` and `(n+1)·2^(E-23)`. The rows are checked by `decide` over rationals; `lo < π < hi`
comes from Mathlib's decimal bounds.
-/
import Mathri.F32.Grid

namespace Mathri.F32

/-- `2^e` as a rational. -/
def pow2Q (e : ℤ) : ℚ := if 0 ≤ e then 2 ^ e.toNat else 1 / 2 ^ (-e).toNat

theorem pow2Q_cast (e : ℤ) : ((pow2Q e : ℚ) : ℝ) = 2 ^ e := by
  unfold pow2Q
  split_ifs with h
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), one_div, ← zpow_neg, neg_neg]

/-- The row `(k, E, n)` separates `kπ ± δ` from the grid, given `lo < π < hi`. -/
def rowOK (lo hi δ : ℚ) (row : ℤ × ℤ × ℤ) : Bool :=
  let (k, E, n) := row
  decide (1 ≤ k) && decide (pow2Q E ≤ k * lo - δ) &&
    decide (n * pow2Q (E - 23) ≤ k * lo - δ) && decide (k * hi + δ < (n + 1) * pow2Q (E - 23))

theorem dist_of_row {lo hi δ : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    {row : ℤ × ℤ × ℤ} (hrow : rowOK lo hi δ row = true) {x : ℝ} (hx : OnGrid x) :
    (δ : ℝ) ≤ |x - row.1 * Real.pi| := by
  obtain ⟨k, E, n⟩ := row
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨hk, hE⟩, hn⟩, hn1⟩ := hrow
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hE' : (2 : ℝ) ^ E ≤ k * lo - δ := by
    rw [← pow2Q_cast]; exact_mod_cast hE
  have hn' : (n : ℝ) * 2 ^ (E - 23) ≤ k * lo - δ := by
    rw [← pow2Q_cast]; exact_mod_cast hn
  have hn1' : (k : ℝ) * hi + δ < (n + 1) * 2 ^ (E - 23) := by
    rw [← pow2Q_cast]; exact_mod_cast hn1
  by_contra hc
  rw [not_le, abs_lt] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hklo : (k : ℝ) * lo < k * Real.pi := mul_lt_mul_of_pos_left hlo (by linarith)
  have hkhi : (k : ℝ) * Real.pi < k * hi := mul_lt_mul_of_pos_left hhi (by linarith)
  have hxlo : (k : ℝ) * lo - δ < x := by simp only at hc1; linarith
  have hxhi : x < (k : ℝ) * hi + δ := by simp only at hc2; linarith
  have hpos : (0 : ℝ) < 2 ^ E := by positivity
  obtain ⟨m, rfl⟩ := exists_int_of_le hx E (by rw [abs_of_pos (by linarith)]; linarith)
  have hq : (0 : ℝ) < 2 ^ (E - 23) := by positivity
  have h1 : (n : ℝ) < m := lt_of_mul_lt_mul_right (by linarith) hq.le
  have h2 : (m : ℝ) < n + 1 := lt_of_mul_lt_mul_right (by linarith) hq.le
  have h1' : n < m := by exact_mod_cast h1
  have h2' : m < n + 1 := by exact_mod_cast h2
  omega

/-- A table whose rows are `k = 1, …, K` in order gives the distance bound for `0 < |k| ≤ K`. -/
theorem dist_of_table {lo hi δ : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi)
    (K : ℕ) (rows : List (ℤ × ℤ × ℤ))
    (hcover : rows.map (·.1) = (List.range K).map (fun i => ((i + 1 : ℕ) : ℤ)))
    (hrows : rows.all (rowOK lo hi δ) = true)
    {x : ℝ} (hx : OnGrid x) (k : ℤ) (hk0 : k ≠ 0) (hkK : |k| ≤ K) :
    (δ : ℝ) ≤ |x - k * Real.pi| := by
  -- the row of `|k|`
  have hk1 : 0 < |k| := abs_pos.2 hk0
  obtain ⟨row, hmem, hrow1⟩ : ∃ row ∈ rows, row.1 = |k| := by
    have : |k| ∈ rows.map (·.1) := by
      rw [hcover, List.mem_map]
      refine ⟨(|k| - 1).toNat, List.mem_range.2 (by omega), by omega⟩
    simpa using this
  have hok := List.all_eq_true.1 hrows row hmem
  rcases le_or_gt 0 k with hk | hk
  · have := dist_of_row hlo hhi hok hx
    rwa [hrow1, abs_of_nonneg hk] at this
  · have hx' : OnGrid (-x) := by
      obtain ⟨m, e, rfl, hm, he⟩ := hx
      exact ⟨-m, e, by push_cast; ring, by rwa [abs_neg], he⟩
    have := dist_of_row hlo hhi hok hx'
    rw [hrow1, abs_of_neg hk] at this
    push_cast at this
    rwa [show -x - -(k : ℝ) * Real.pi = -(x - k * Real.pi) by ring, abs_neg] at this

/-- The row of `k`: the binade of `k·lo - δ` and the grid point at or below it. Any function would
do (`rowOK` checks the row); this one is right whenever a row exists. -/
def rowOf (lo δ : ℚ) (k : ℕ) : ℤ × ℤ × ℤ :=
  let a := (k : ℚ) * lo - δ
  let e0 : ℤ := (a.num.natAbs.log2 : ℤ) - (a.den.log2 : ℤ)
  let E := if pow2Q e0 ≤ a then e0 else e0 - 1
  ((k : ℤ), E, ⌊a / pow2Q (E - 23)⌋)

/-- The distance bound from rows computed by `rowOf`. -/
theorem dist_of_rowOf {lo hi δ : ℚ} (hlo : (lo : ℝ) < Real.pi) (hhi : Real.pi < hi) (K : ℕ)
    (hrows : (List.range K).all (fun i => rowOK lo hi δ (rowOf lo δ (i + 1))) = true)
    {x : ℝ} (hx : OnGrid x) (k : ℤ) (hk0 : k ≠ 0) (hkK : |k| ≤ K) :
    (δ : ℝ) ≤ |x - k * Real.pi| := by
  refine dist_of_table hlo hhi K ((List.range K).map (fun i => rowOf lo δ (i + 1))) ?_ ?_ hx k hk0
    hkK
  · simp [List.map_map, Function.comp_def, rowOf]
  · rw [List.all_map]; exact hrows

end Mathri.F32
