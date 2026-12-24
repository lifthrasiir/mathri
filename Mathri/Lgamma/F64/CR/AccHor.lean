/-
Horner's scheme in fixed point `2^-192` with truncated products (`Mathri.Lgamma.fhor`) against the
exact polynomial: on `|z/2^192| ≤ R` within `hErr R n` units, `n` the number of coefficients
(`fhor_err`). With `R ≤ 2` that is at most `2^n` (`hErr_le_two_pow`).
-/
module

public import Mathri.Lgamma.F64.CR.Acc
public import Mathri.Real.ListPoly

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real

/-- The truncated product is within `1` of the exact one, in units of `2^-192`. -/
theorem abs_fmul_sub_le (a b : ℤ) : |(fmul a b : ℝ) - (a : ℝ) * b / 2 ^ 192| ≤ 1 := by
  unfold fmul
  have h1 := Int.tmod_add_mul_tdiv (a * b) (2 ^ 192)
  have h2 : |(a * b).tmod (2 ^ 192)| < 2 ^ 192 := by
    have := Int.natAbs_tmod (a * b) (2 ^ 192)
    have hlt : ((a * b).tmod (2 ^ 192)).natAbs < 2 ^ 192 := by
      rw [this]
      exact Nat.mod_lt _ (by positivity)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hlt
  set q := (a * b).tdiv (2 ^ 192) with hq
  set m := (a * b).tmod (2 ^ 192) with hm
  have h3 : |(m : ℝ)| ≤ 2 ^ 192 := by
    have : |m| ≤ 2 ^ 192 := le_of_lt h2
    exact_mod_cast this
  have h4 : (m : ℝ) + 2 ^ 192 * (q : ℝ) = (a : ℝ) * b := by exact_mod_cast h1
  have e : (q : ℝ) - (a : ℝ) * b / 2 ^ 192 = -((m : ℝ) / 2 ^ 192) := by
    rw [← h4]
    field_simp
    ring
  rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192),
    div_le_one (by positivity)]
  exact h3

/-- The coefficients as rationals, at `2^-192`. -/
def fixP (as : List ℤ) : List ℚ := as.map fun a => (a : ℚ) / 2 ^ 192

/-- The bound of `fhor_err`: `e₁ = 0`, `eₙ₊₁ = R·eₙ + 1`. -/
noncomputable def hErr (R : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => R * hErr R (n + 1) + 1

theorem hErr_nonneg {R : ℝ} (hR : 0 ≤ R) : ∀ n, 0 ≤ hErr R n
  | 0 => le_refl _
  | 1 => le_refl _
  | n + 2 => by
      have := mul_nonneg hR (hErr_nonneg hR (n + 1))
      simp only [hErr]
      linarith only [this]

theorem hErr_le_two_pow {R : ℝ} (hR : 0 ≤ R) (hR2 : R ≤ 2) : ∀ n, hErr R n + 1 ≤ 2 ^ n
  | 0 => by simp [hErr]
  | 1 => by norm_num [hErr]
  | n + 2 => by
      have ih := hErr_le_two_pow hR hR2 (n + 1)
      have h0 := hErr_nonneg hR (n + 1)
      have h1 := mul_le_mul_of_nonneg_right hR2 h0
      simp only [hErr]
      rw [pow_succ]
      linarith only [ih, h0, h1]

/-- **Horner's scheme with truncated products** is within `hErr R n` units of the polynomial, for
`|z/2^192| ≤ R`. -/
theorem fhor_err {R : ℝ} {z : ℤ} (hz : |(z : ℝ) / 2 ^ 192| ≤ R) : ∀ as : List ℤ,
    |(fhor z as : ℝ) - 2 ^ 192 * pv (fixP as) ((z : ℝ) / 2 ^ 192)| ≤ hErr R as.length
  | [] => by simp [fhor, fixP, hErr]
  | [a] => by
      have e : (2 : ℝ) ^ 192 * ((a : ℝ) / 2 ^ 192) = a := by
        field_simp
      simp [fhor, fixP, hErr, e]
  | a :: a' :: as => by
      have ih := fhor_err hz (a' :: as)
      have hR : 0 ≤ R := (abs_nonneg _).trans hz
      set v : ℝ := (z : ℝ) / 2 ^ 192 with hv
      set H := fhor z (a' :: as) with hH
      set S := pv (fixP (a' :: as)) v with hS
      have hP : pv (fixP (a :: a' :: as)) v = (a : ℝ) / 2 ^ 192 + v * S := by
        simp [fixP, hS]
      have hf : fhor z (a :: a' :: as) = a + fmul z H := rfl
      rw [hf, hP]
      have e1 := abs_fmul_sub_le z H
      have e2 : |v * ((H : ℝ) - 2 ^ 192 * S)| ≤ R * hErr R (a' :: as).length := by
        rw [abs_mul]
        exact mul_le_mul hz ih (abs_nonneg _) hR
      have hsplit : ((a + fmul z H : ℤ) : ℝ) - 2 ^ 192 * ((a : ℝ) / 2 ^ 192 + v * S) =
          ((fmul z H : ℝ) - (z : ℝ) * H / 2 ^ 192) + v * ((H : ℝ) - 2 ^ 192 * S) := by
        push_cast
        rw [hv]
        field_simp
        ring
      rw [hsplit]
      have hlen : (a :: a' :: as).length = as.length + 2 := rfl
      have hlen' : (a' :: as).length = as.length + 1 := rfl
      rw [hlen]
      rw [hlen'] at e2
      simp only [hErr]
      refine (abs_add_le _ _).trans ?_
      rw [add_comm (R * _)]
      exact add_le_add e1 e2

end Mathri.Lgamma
