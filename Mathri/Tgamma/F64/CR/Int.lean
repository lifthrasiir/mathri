/-
`tgamma` at the positive integers: `tgInt_spec`, the table of the cells of `(n - 1)!`
(`Mathri.Tgamma.F64.CR.IntData.tgInt`), checked by the kernel against the exact factorials.
-/
module

public import Mathri.Tgamma.F64.CR.IntData
public import Mathri.F64.Cell
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64
open Mathri.Tgamma.F64.CR.IntData (tgInt)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2500

/-- The check of the cell `k` of `i!`: exact and even (a binary64) for `i ≤ 22`, strictly inside
the cell otherwise. -/
def tgIntOK (i k : ℕ) : Bool :=
  let K := k / 2 ^ 53
  let b := 2 ^ 53 + k % 2 ^ 53
  let f := i.factorial * 2 ^ 1076
  decide (1 ≤ K) && decide (K ≤ 2045) &&
    if i ≤ 22 then decide (b * 2 ^ K = f) && decide (k % 2 = 0)
    else decide (b * 2 ^ K < f) && decide (f < (b + 1) * 2 ^ K)

private theorem tgInt_ok :
    (List.range 171).all (fun i => tgIntOK i (tgInt.getD i 0)) = true := by
  decide +kernel

/-- The point of the cell `k` with `K = k / 2^53 ≥ 1` and its successor. -/
private theorem g54_of {k : ℕ} (hK : 1 ≤ k / 2 ^ 53) :
    g54 k = ((2 ^ 53 + k % 2 ^ 53 : ℕ) : ℝ) * 2 ^ (((k / 2 ^ 53 : ℕ) : ℤ) - 1076) ∧
      g54 (k + 1) =
        ((2 ^ 53 + k % 2 ^ 53 + 1 : ℕ) : ℝ) * 2 ^ (((k / 2 ^ 53 : ℕ) : ℤ) - 1076) := by
  obtain ⟨N, E, -, -, -, -, hg⟩ := g54_scale k
  have h0 : g54 k = ((2 ^ 53 + k % 2 ^ 53 : ℕ) : ℝ) * 2 ^ (((k / 2 ^ 53 : ℕ) : ℤ) - 1076) := by
    unfold g54
    rw [ite_eq_right (by omega)]
  refine ⟨h0, ?_⟩
  unfold g54
  rw [ite_eq_right (by omega)]
  by_cases h : k % 2 ^ 53 + 1 < 2 ^ 53
  · rw [show (k + 1) / 2 ^ 53 = k / 2 ^ 53 by omega,
      show (k + 1) % 2 ^ 53 = k % 2 ^ 53 + 1 by omega, Nat.add_assoc]
  · rw [show (k + 1) / 2 ^ 53 = k / 2 ^ 53 + 1 by omega, show (k + 1) % 2 ^ 53 = 0 by omega,
      show 2 ^ 53 + k % 2 ^ 53 + 1 = 2 ^ 54 by omega,
      show (((k / 2 ^ 53 + 1 : ℕ) : ℤ) - 1076) = (((k / 2 ^ 53 : ℕ) : ℤ) - 1076) + 1 by
        push_cast; ring, zpow_add_one₀ (by norm_num)]
    push_cast; ring

/-- **The positive integers**: the cell of `tgInt` at `n - 1` is that of `Γ(n)`, exactly for
`n ≤ 23`. -/
theorem tgInt_spec {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 171) :
    let k := tgInt.getD (n - 1) 0
    k < 2047 * 2 ^ 53 ∧
      (n ≤ 23 → g54 k = Real.Gamma n ∧ k % 2 = 0) ∧
      (23 < n → g54 k < Real.Gamma n ∧ Real.Gamma n < g54 (k + 1)) := by
  intro k
  have hok := (List.all_eq_true.1 tgInt_ok) (n - 1) (List.mem_range.2 (by omega))
  change tgIntOK (n - 1) k = true at hok
  have hG : Real.Gamma n = ((n - 1).factorial : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]
    congr 1
    rw [Nat.cast_sub h1]; ring
  unfold tgIntOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hK1, hK2⟩, hc⟩ := hok
  refine ⟨by omega, ?_⟩
  obtain ⟨e0, e1⟩ := g54_of hK1
  have hs : (0 : ℝ) < 2 ^ (1076 : ℕ) := pow_pos two_pos _
  have hp : ∀ m : ℕ, (m : ℝ) * 2 ^ (((k / 2 ^ 53 : ℕ) : ℤ) - 1076) =
      ((m * 2 ^ (k / 2 ^ 53) : ℕ) : ℝ) / 2 ^ (1076 : ℕ) := by
    intro m
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_assoc]
    rfl
  have hf : Real.Gamma n = (((n - 1).factorial * 2 ^ 1076 : ℕ) : ℝ) / 2 ^ (1076 : ℕ) := by
    rw [hG, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hs.ne']
  rw [e0, e1, hp, hp, hf]
  constructor
  · intro hn
    rw [ite_eq_left (show n - 1 ≤ 22 by omega)] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨by rw [hc.1], hc.2⟩
  · intro hn
    rw [ite_eq_right (show ¬n - 1 ≤ 22 by omega)] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨div_lt_div_of_pos_right (Nat.cast_lt.2 hc.1) hs,
      div_lt_div_of_pos_right (Nat.cast_lt.2 hc.2) hs⟩

end Mathri.Tgamma
