/-
From the lanes to the cells of the 25-bit grid (`Mathri.F32.g25`), and the range of `F(x)`.

* `cell_of_far`: a value `V ≥ 2^-126` with no point `(2^24 + i)·2^(K-24)` of the grid within
  `b ≤ V/2^30` lies, widened by `b`, inside one cell.
* `two_pow_lt_sinh`, `tanh_top`, `self_le_artanh`: the bounds on `F(x)` over the domains.
-/
module

public import Mathri.F32.Cell
public import Mathri.F32.CellReal
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

namespace Mathri.Asinh.F32.CR.CellPoly

open Mathri.F32

private theorem two_add (K : ℤ) (n : ℕ) : (2 : ℝ) ^ (K + n) = 2 ^ n * 2 ^ K := by
  rw [zpow_add₀ (by norm_num), zpow_natCast, mul_comm]

/-- **A value in one cell**: `V ≥ 2^-126`, `0 ≤ b ≤ V/2^30`, and no point `(2^24 + i)·2^(K-24)`,
`2^K ≤ V + b`, `V < 2^(K+1)`, within `b` of `V`. -/
theorem cell_of_far {V b : ℝ} (hV : (2 : ℝ) ^ (-126 : ℤ) ≤ V) (hb0 : 0 ≤ b) (hb : b ≤ V / 2 ^ 30)
    (hfar : ∀ (K : ℤ) (i : ℕ), i < 2 ^ 24 → (2 : ℝ) ^ K ≤ V + b → V < 2 ^ (K + 1) →
      |((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ (K - 24) - V| ≤ b → False) :
    ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1) := by
  have hV0 : 0 < V := lt_of_lt_of_le (zpow_pos (by norm_num) _) hV
  set KB := Int.log 2 V
  have hl1 : (2 : ℝ) ^ KB ≤ V := Int.zpow_log_le_self (by norm_num) hV0
  have hl2 : V < 2 ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) V
  have hKB : -126 ≤ KB := by
    by_contra h
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-126 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [hl2, this, hV]
  set K := KB - 24 with hKdef
  set u : ℝ := 2 ^ K with hu
  have hu0 : 0 < u := zpow_pos (by norm_num) K
  have hV1 : (2 : ℝ) ^ 24 * u ≤ V := by
    rwa [hu, ← two_add, show K + (24 : ℕ) = KB by push_cast; omega]
  have hV2 : V < 2 ^ 25 * u := by
    rwa [hu, ← two_add, show K + (25 : ℕ) = KB + 1 by push_cast; omega]
  have hbu : b < u / 32 := by
    have : V / 2 ^ 30 < u / 32 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hV2, hu0]
    linarith only [hb, this]
  have cancel : ∀ a c : ℝ, a * u < c * u → a < c := fun a c h => lt_of_mul_lt_mul_right h hu0.le
  -- no multiple of `2^K` within `b` of `V`
  have nomult : ∀ k : ℕ, V - b ≤ k * u → (k : ℝ) * u ≤ V + b → False := by
    intro k h1 h2
    have hk1 : 2 ^ 24 ≤ k := by
      have e : ((k : ℝ) + 1) * u = k * u + u := by ring
      have : (2 : ℝ) ^ 24 < k + 1 := cancel _ _ (by linarith only [h1, hV1, hbu, hb0, e, hu0])
      have : ((2 ^ 24 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith only [this]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hk2 : k ≤ 2 ^ 25 := by
      have e : ((2 : ℝ) ^ 25 + 1) * u = 2 ^ 25 * u + u := by ring
      have : (k : ℝ) < 2 ^ 25 + 1 := cancel _ _ (by linarith only [h2, hV2, hbu, hb0, e, hu0])
      have : ((k : ℕ) : ℝ) < ((2 ^ 25 + 1 : ℕ) : ℝ) := by push_cast; linarith only [this]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hab : |(k : ℝ) * u - V| ≤ b := by rw [abs_le]; constructor <;> linarith only [h1, h2]
    rcases Nat.lt_or_ge k (2 ^ 25) with hk | hk
    · refine hfar KB (k - 2 ^ 24) (by omega) ?_ hl2 ?_
      · linarith only [hl1, hb0]
      · have e : (((2 ^ 24 + (k - 2 ^ 24) : ℕ) : ℝ)) * 2 ^ (KB - 24) = k * u := by
          rw [show 2 ^ 24 + (k - 2 ^ 24) = k by omega]
        rwa [e]
    · have hk' : k = 2 ^ 25 := by omega
      have e1 : (2 : ℝ) ^ (KB + 1) = k * u := by
        rw [hk', hu, hKdef, show KB + 1 = KB - 24 + (25 : ℕ) by push_cast; ring, two_add]; push_cast
        ring
      refine hfar (KB + 1) 0 (by norm_num) (by linarith only [e1, h2]) ?_ ?_
      · have : (2 : ℝ) ^ (KB + 1 + 1) = 2 * 2 ^ (KB + 1) := by
          rw [zpow_add_one₀ (by norm_num)]; ring
        have hp := zpow_pos (a := (2 : ℝ)) (by norm_num) (KB + 1)
        linarith only [this, hl2, hp]
      · have e : (((2 ^ 24 + 0 : ℕ) : ℝ)) * 2 ^ (KB + 1 - 24) = k * u := by
          rw [← e1, show KB + 1 = KB + 1 - 24 + (24 : ℕ) by push_cast; ring, two_add]
          push_cast; ring_nf
        rwa [e]
  -- the cell `(N·2^K, (N+1)·2^K)`
  have hq0 : 0 ≤ (V - b) / u := div_nonneg (by linarith only [hb, hV0]) hu0.le
  set N := ⌊(V - b) / u⌋₊
  have hN1 : (N : ℝ) * u ≤ V - b := (le_div_iff₀ hu0).1 (Nat.floor_le hq0)
  have hN2 : V - b < ((N : ℝ) + 1) * u := (div_lt_iff₀ hu0).1 (Nat.lt_floor_add_one _)
  have c1 : (N : ℝ) * u < V - b :=
    lt_of_le_of_ne hN1 fun h => nomult N h.ge (by linarith only [hN1, hb0])
  have c2 : V + b < ((N : ℝ) + 1) * u := by
    by_contra h
    exact nomult (N + 1) (by push_cast; linarith only [hN2]) (by push_cast; linarith only [h])
  have hN24 : 2 ^ 24 ≤ N := by
    have : (2 : ℝ) ^ 24 < N + 1 := cancel _ _ (by linarith only [c2, hV1, hb0])
    have : ((2 ^ 24 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith only [this]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hN25 : N < 2 ^ 25 := by
    have : (N : ℝ) < 2 ^ 25 := cancel _ _ (by linarith only [c1, hV2, hb0])
    have : ((N : ℕ) : ℝ) < ((2 ^ 25 : ℕ) : ℝ) := by push_cast; linarith only [this]
    exact_mod_cast this
  obtain ⟨g1, g2⟩ := g25_cellIdx (K := K) (by omega) hN25 (Or.inr hN24)
  exact ⟨cellIdx K N, by rw [g1]; exact c1, by rw [g2]; exact c2⟩

/-! ## The range of `F(x)` -/

/-- `2^128 < sinh 89.43`. -/
theorem two_pow_lt_sinh : (2 : ℝ) ^ 128 < Real.sinh (8943 / 100) := by
  have l2 := Real.log_two_lt_d9
  have e129 : Real.exp (129 * Real.log 2) = 2 ^ 129 := by
    rw [show (129 : ℝ) * Real.log 2 = ((129 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log two_pos]
  have hca : 14 / 1000 ≤ 8943 / 100 - 129 * Real.log 2 := by linarith only [l2]
  have h1 := Real.add_one_le_exp (8943 / 100 - 129 * Real.log 2)
  have hexp : Real.exp (8943 / 100) = 2 ^ 129 * Real.exp (8943 / 100 - 129 * Real.log 2) := by
    rw [← e129, ← Real.exp_add, add_sub_cancel]
  have hneg : Real.exp (-(8943 / 100)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [Real.sinh_eq, hexp]
  linarith only [hca, h1, hneg]

/-- `1 - 2^-24 < tanh 8.6644`: `e^17.3288 > 2^25`. -/
theorem tanh_top : (1 : ℝ) - 1 / 2 ^ 24 < Real.tanh (86644 / 10000) := by
  have l2 := Real.log_two_lt_d9
  have e25 : Real.exp (25 * Real.log 2) = 2 ^ 25 := by
    rw [show (25 : ℝ) * Real.log 2 = ((25 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
      Real.exp_log two_pos]
  have hca : 0 ≤ 2 * (86644 / 10000) - 25 * Real.log 2 := by linarith only [l2]
  have h1 := Real.add_one_le_exp (2 * (86644 / 10000) - 25 * Real.log 2)
  have hexp : Real.exp (2 * (86644 / 10000)) =
      2 ^ 25 * Real.exp (2 * (86644 / 10000) - 25 * Real.log 2) := by
    rw [← e25, ← Real.exp_add, add_sub_cancel]
  have hE : (2 : ℝ) ^ 25 ≤ Real.exp (2 * (86644 / 10000)) := by
    rw [hexp]; nlinarith only [hca, h1]
  have ht : Real.tanh (86644 / 10000) = 1 - 2 / (Real.exp (2 * (86644 / 10000)) + 1) := by
    have h := Real.exp_pos (86644 / 10000 : ℝ)
    have e2 : Real.exp (2 * (86644 / 10000)) = Real.exp (86644 / 10000) * Real.exp (86644 / 10000) := by
      rw [← Real.exp_add]; ring_nf
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e2]
    field_simp
    ring
  rw [ht]
  have : 2 / (Real.exp (2 * (86644 / 10000)) + 1) < 1 / 2 ^ 24 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hE]
  linarith only [this]

/-- `tanh y ≤ y` for `0 ≤ y ≤ 1/2`, from `e^(2y)·(1 - y) ≤ 1 + y`. -/
private theorem tanh_le_self {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : Real.tanh y ≤ y := by
  have hx : |2 * y| ≤ 1 := by rw [abs_of_nonneg (by linarith only [h0])]; linarith only [h1]
  have hb := Real.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have hE := (abs_le.1 hb).2
  rw [abs_of_nonneg (by linarith only [h0])] at hE
  set E := Real.exp (2 * y)
  have hE0 : 0 < E := Real.exp_pos _
  have ht : Real.tanh y = (E - 1) / (E + 1) := by
    have h := Real.exp_pos y
    have e2 : E = Real.exp y * Real.exp y := by simp only [E]; rw [← Real.exp_add]; ring_nf
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, e2]
    field_simp
  rw [ht, div_le_iff₀ (by linarith only [hE0])]
  have hy3 : 0 ≤ y ^ 3 := by positivity
  have hy4 : 0 ≤ y ^ 4 := by positivity
  have hm := mul_le_mul_of_nonneg_right hE (show 0 ≤ 1 - y by linarith only [h1])
  nlinarith only [hm, h0, h1, hy3, hy4]

/-- `y ≤ artanh y` for `0 ≤ y ≤ 1/2`. -/
theorem self_le_artanh {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : y ≤ Real.artanh y := by
  have ht := tanh_le_self h0 h1
  have := Real.artanh_le_artanh (Real.neg_one_lt_tanh y) (by linarith only [h1]) ht
  rwa [Real.artanh_tanh] at this

end Mathri.Asinh.F32.CR.CellPoly
