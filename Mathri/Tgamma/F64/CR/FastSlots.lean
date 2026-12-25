/-
The padded product slots of the fast paths' chains: the constants of p0's slots (`fac_vals`)
and the product of a padded list (`prod_pad`).
-/
module

public import Mathri.Tgamma.F64.MidFn
public import Mathri.Tgamma.F64.Chain

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP pdMA)

set_option exponentiation.threshold 2000

/-- The constants of p0's slot `k`. -/
theorem fac_vals {k : ℕ} (hk : k < 8) :
    (Fin64 (f64w (facPC.getD k 0)) ∧ val (f64w (facPC.getD k 0)) = k + 1) ∧
    (Fin64 (f64w (facNC.getD k 0)) ∧ val (f64w (facNC.getD k 0)) = -k) ∧
    (Fin64 (f64w (facPA.getD k 0)) ∧ val (f64w (facPA.getD k 0)) = k + 3 / 2) ∧
    (Fin64 (f64w (facNA.getD k 0)) ∧ val (f64w (facNA.getD k 0)) = -1 / 2 - k) := by
  have h := List.all_eq_true.1 fac_words k (List.mem_range.2 hk)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨f1, v1⟩ := of_decodes h1
  obtain ⟨f2, v2⟩ := of_decodes h2
  obtain ⟨f3, v3⟩ := of_decodes h3
  obtain ⟨f4, v4⟩ := of_decodes h4
  push_cast at v1 v2 v3 v4
  exact ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩⟩

/-- The word of `1`. -/
theorem one_vals : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1 := by
  have d : decodes wOne64 1 = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes d
  push_cast at v
  exact ⟨f, v⟩

theorem half_vals : Fin64 (f64w wHalf64) ∧ val (f64w wHalf64) = 1 / 2 := by
  have d : decodes wHalf64 (1 / 2) = true := by decide +kernel
  obtain ⟨f, v⟩ := of_decodes d
  push_cast at v
  exact ⟨f, v⟩

/-- The product of a list padded with ones. -/
theorem prod_pad (a : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∏ j ∈ Finset.range n, (if j < m then a j else 1) = ∏ j ∈ Finset.range m, a j := by
  rw [← Finset.prod_subset (Finset.range_mono h) (fun j _ hj => by
    rw [Finset.mem_range] at hj; exact ite_eq_right hj)]
  exact Finset.prod_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj)

/-- The slot `k` for `n ≥ 1`, `n = M`. -/
theorem slot_pos {x r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) {k : ℕ} (hk : k < 8) :
    tgFac true x r k =
      if k < M.toNat - 1 then x - f64w (facPC.getD k 0) else f64w wOne64 := by
  obtain ⟨-, -, ⟨fa, va⟩, -⟩ := fac_vals hk
  have e : f64w (facPA.getD k 0) < r ↔ k < M.toNat - 1 := by
    rw [lt_iff fa fr, va, vr]
    constructor
    · intro h
      have h1 : ((k : ℤ) + 1 : ℝ) < (M : ℝ) := by push_cast; linarith only [h]
      have h2 : (k : ℤ) + 1 < M := by exact_mod_cast h1
      omega
    · intro h
      have h2 : (k : ℤ) + 2 ≤ M := by omega
      have h1 : (k : ℝ) + 2 ≤ M := by exact_mod_cast h2
      linarith only [h1]
  unfold tgFac
  simp only [↓reduceIte, decide_eq_true_eq, e]

/-- The slot `k` for `n ≤ 0`, `n = M`. -/
theorem slot_neg {x r : Binary64} (fr : Fin64 r) {M : ℤ} (vr : val r = M) {k : ℕ} (hk : k < 8) :
    tgFac false x r k =
      if k < (-M).toNat then x - f64w (facNC.getD k 0) else f64w wOne64 := by
  obtain ⟨-, -, -, ⟨fa, va⟩⟩ := fac_vals hk
  have e : r < f64w (facNA.getD k 0) ↔ k < (-M).toNat := by
    rw [lt_iff fr fa, va, vr]
    constructor
    · intro h
      have h1 : (M : ℝ) < ((-k : ℤ) : ℝ) := by push_cast; linarith only [h]
      have h2 : M < -(k : ℤ) := by exact_mod_cast h1
      omega
    · intro h
      have h2 : M + 1 ≤ -(k : ℤ) := by omega
      have h1 : (M : ℝ) + 1 ≤ -(k : ℝ) := by exact_mod_cast h2
      linarith only [h1]
  unfold tgFac
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, e]

end Mathri.Tgamma
