/-
The double-double `th + tl ≈ x + √(x² - 1)` of the binary64 `acosh` program of every mode
(`Mathri.Asinh.acmT`), on real numbers, every operation within `2^-52·|v| + E` of its exact result
`v` (`Mathri.Exp2.weakM`). With `u = x - 1` (exact), `Y = u²` and `V = 2u` (exact),
`x² - 1 = V + Y`: `acm_s` and `acm_sum` for `sh`, `sl` and `a2l` against `V + Y`; the square root
and its correction are `asinh`'s (`Mathri.Asinh.asm_r`, `asm_rl`); `acm_t` for the last sum,
`x` the larger term.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64

set_option exponentiation.threshold 2000

/-- `sh = RM(P + V)` against `V + Y`. -/
theorem acm_s {Y P V S1 E : ℝ} (hY0 : 0 ≤ Y) (hV0 : 0 ≤ V) (hVY : 1 / 2 ^ 60 ≤ V + Y)
    (hP : |P - Y| ≤ 1 / 2 ^ 52 * |Y| + E)
    (hS1 : |S1 - (V + P)| ≤ 1 / 2 ^ 52 * |V + P| + E) (hE : E ≤ 1 / 2 ^ 199) :
    |S1 - (V + Y)| ≤ (V + Y) / 2 ^ 50 := by
  rw [abs_of_nonneg hY0] at hP
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  have hVP : 0 ≤ V + P := by linarith only [p1, hY0, hV0, hE, hVY]
  rw [abs_of_nonneg hVP] at hS1
  obtain ⟨s1, s2⟩ := abs_le.1 hS1
  rw [abs_le]; constructor <;> linarith only [s1, s2, p1, p2, hY0, hV0, hE, hVY]

/-- The sum `S1 + (S2 + Q)` of `sh`, `sl` and `a2l` against `V + Y`. -/
theorem acm_sum {Y P V Q S1 S2 : ℝ} (hY0 : 0 ≤ Y) (hY : Y ≤ 2 ^ 50) (hV0 : 0 ≤ V)
    (hV : V ≤ 2 ^ 26) (hVY : 1 / 2 ^ 60 ≤ V + Y)
    (eP : |P - Y| ≤ 1 / 2 ^ 52 * |Y| + 1 / 2 ^ 199)
    (eQ : |Q - (Y - P)| ≤ 1 / 2 ^ 52 * |Y - P| + 1 / 2 ^ 199)
    (eS1 : |S1 - (V + P)| ≤ 1 / 2 ^ 52 * |V + P| + 1 / 2 ^ 199)
    (eS2 : |S2 - (V + P - S1)| ≤ 1 / 2 ^ 52 * |V + P - S1| + 1 / 2 ^ 199) :
    |S1 + (S2 + Q) - (V + Y)| ≤ (V + Y) / 2 ^ 100 ∧ |S2| ≤ 2 ∧ |Q| ≤ 2 := by
  rw [abs_of_nonneg hY0] at eP
  obtain ⟨p1, p2⟩ := abs_le.1 eP
  have hVP : 0 ≤ V + P := by linarith only [p1, hY0, hV0, hVY]
  rw [abs_of_nonneg hVP] at eS1
  have dP : |Y - P| ≤ 1 / 2 ^ 52 * Y + 1 / 2 ^ 199 := by
    rw [abs_sub_comm]; exact eP
  have dS : |V + P - S1| ≤ 1 / 2 ^ 52 * (V + P) + 1 / 2 ^ 199 := by
    rw [abs_sub_comm]; exact eS1
  have k3 := mul_le_mul_of_nonneg_left dP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have k2 := mul_le_mul_of_nonneg_left dS (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have e : S1 + (S2 + Q) - (V + Y) = (S2 - (V + P - S1)) + (Q - (Y - P)) := by ring
  have bQ := abs_le_of_sub eQ
  have bS2 := abs_le_of_sub eS2
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    have := abs_add_le (S2 - (V + P - S1)) (Q - (Y - P))
    linarith only [this, eS2, eQ, k2, k3, p2, hY0, hV0, hVY]
  · linarith only [bS2, dS, k2, p2, hY0, hY, hV]
  · linarith only [bQ, dP, k3, hY0, hY]

/-- **The sum** `th + tl` against `x + q`, `th = RM(x + R)`, `th - x` exact,
`tl0 = RM(R - (th - x))`, `tl = RM(tl0 + rl)`. -/
theorem acm_t {x q R rl th tl0 tl E : ℝ} (hx : 1 ≤ x) (hq : 0 < q) (hR : |R - q| ≤ q / 2 ^ 49)
    (hnew : |R + rl - q| ≤ q / 2 ^ 95) (hrl : |rl| ≤ 6 * q / 2 ^ 51)
    (hth : |th - (x + R)| ≤ 1 / 2 ^ 52 * |x + R| + E)
    (htl0 : |tl0 - (R - (th - x))| ≤ 1 / 2 ^ 52 * |R - (th - x)| + E)
    (htl : |tl - (tl0 + rl)| ≤ 1 / 2 ^ 52 * |tl0 + rl| + E)
    (hE : E ≤ 1 / 2 ^ 199) :
    |th + tl - (x + q)| ≤ (x + q) / 2 ^ 94 ∧ |tl| ≤ th / 2 ^ 47 := by
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hRx : 0 ≤ x + R := by linarith only [r1, hq, hx]
  rw [abs_of_nonneg hRx] at hth
  obtain ⟨t1, t2⟩ := abs_le.1 hth
  have bX : |R - (th - x)| ≤ (x + R) / 2 ^ 52 + E := by
    rw [show R - (th - x) = -(th - (x + R)) by ring, abs_neg]; linarith only [hth]
  have bt0 : |tl0| ≤ (x + R) / 2 ^ 51 + 2 * E := by
    have k := abs_add_le (R - (th - x)) (tl0 - (R - (th - x)))
    rw [add_sub_cancel] at k
    have := mul_le_mul_of_nonneg_left bX (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [k, htl0, bX, this, hRx, hE, hx, r1, hq]
  have b1 : |tl0 + rl| ≤ (x + R) / 2 ^ 51 + 2 * E + 6 * q / 2 ^ 51 := by
    have := abs_add_le tl0 rl; linarith only [this, bt0, hrl]
  have e : th + tl - (x + q) = (tl - (tl0 + rl)) + (tl0 - (R - (th - x))) + (R + rl - q) := by
    ring
  have hE0 : E ≤ x / 2 ^ 190 := by linarith only [hE, hx]
  refine ⟨?_, ?_⟩
  · rw [e]
    have k := abs_add_three (tl - (tl0 + rl)) (tl0 - (R - (th - x))) (R + rl - q)
    have k2 := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have k3 := mul_le_mul_of_nonneg_left bX (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [k, htl, htl0, k2, k3, hnew, r2, hq, hx, hE0]
  · have := abs_add_le (tl0 + rl) (tl - (tl0 + rl)); rw [add_sub_cancel] at this
    have k2 := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this, b1, htl, k2, t1, r1, r2, hq, hx, hE0]

end Mathri.Asinh
