/-
The polynomial of `exp_p30`, `exp2_p30` and `exp10_p30` (`Mathri.Exp2.F64.P30.Fn`) in `t = z·log b`:
`p30Pol t = 1 + b1·t + … + b5·t^5`, the relative minimax fit of `e^t` on `|t| ≤ 0.3466` with constant
term `1`, is within `94·10^-9·e^t` of `e^t` there (`p30_cert`; the fit has `91.52·10^-9`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Exp2

/-- The coefficients. -/
def p30b1 : ℚ := 9007196616134747/9007199254740992
def p30b2 : ℚ := 2251761500364109/4503599627370496
def p30b3 : ℚ := 6005148918763883/36028797018963968
def p30b4 : ℚ := 3019066509225967/72057594037927936
def p30b5 : ℚ := 4779037294595473/576460752303423488

/-- The polynomial. -/
noncomputable def p30Pol (t : ℝ) : ℝ :=
  1 + p30b1 * t + p30b2 * t ^ 2 + p30b3 * t ^ 3 + p30b4 * t ^ 4 + p30b5 * t ^ 5

set_option maxRecDepth 10000 in
private theorem resid_le : ∀ t ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    |t * (-2638606245/9007199254740992 + t * (-38313321139/4503599627370496 + t * (1048246809665/108086391056891904 + t * (50000272936909/216172782113783808 + t * (-372034618995841/8646911284551352320 + t * (-1/720 + t * (-1/5040 + t * (-1/40320 + t * (-1/362880)))))))))| + 1 / 2 ^ 36 ≤
      94 / 10 ^ 9 * Real.exp t := by
  interval (precision := 128) (degree := 40) (depth := 20)

/-- **The polynomial against `e^t`.** -/
theorem p30_cert {t : ℝ} (ht : |t| ≤ 1733 / 5000) : |p30Pol t - Real.exp t| ≤ 94 / 10 ^ 9 * Real.exp t := by
  have h1 := resid_le t ⟨by linarith only [(abs_le.1 ht).1], (abs_le.1 ht).2⟩
  have hb := Real.exp_bound (x := t) (ht.trans (by norm_num)) (n := 10) (by norm_num)
  have hp : |t| ^ 10 ≤ (1733 / 5000) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) ht 10
  have hb' : |Real.exp t - ∑ i ∈ Finset.range 10, t ^ i / (i.factorial : ℝ)| ≤ 1 / 2 ^ 36 := by
    refine hb.trans ?_
    norm_num [Nat.factorial] at hp ⊢; linarith only [hp]
  have e : p30Pol t - ∑ i ∈ Finset.range 10, t ^ i / (i.factorial : ℝ) =
      t * (-2638606245/9007199254740992 + t * (-38313321139/4503599627370496 + t * (1048246809665/108086391056891904 + t * (50000272936909/216172782113783808 + t * (-372034618995841/8646911284551352320 + t * (-1/720 + t * (-1/5040 + t * (-1/40320 + t * (-1/362880))))))))) := by
    unfold p30Pol p30b1 p30b2 p30b3 p30b4 p30b5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [← e] at h1
  have h2 := abs_sub (p30Pol t - ∑ i ∈ Finset.range 10, t ^ i / (i.factorial : ℝ))
    (Real.exp t - ∑ i ∈ Finset.range 10, t ^ i / (i.factorial : ℝ))
  rw [sub_sub_sub_cancel_right] at h2
  linarith only [h1, h2, hb']

end Mathri.Exp2
