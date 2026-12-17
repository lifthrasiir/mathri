/-
The kernel of the binary32 `log10p1` below `2^-13` in any rounding mode (`l1Tiny_spec`):
`K = a·(C1 + x·(C2 + x·(C3 + x·C4)))`, `a = |x|`, lies within `4·2^-52·|F|` of
`|F| = |log10(1 + x)|`. The polynomial is within `0.5·2^-52·a` of `|F|` (`tiny_real`: the series of
`log(1 + x)` to degree 4, and the coefficients within `2^-56` of `±1/(i·ln 10)`), its seven roundings
within `0.88·2^-52·a` (each product by `x` scales the error before it by `|x| ≤ 2^-13`), and
`|F| ≥ 0.434·a`.
-/
module

public import Mathri.Log10p1.F32.Fn
public import Mathri.Log10p1.Real
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.Real.Log2
import Mathri.F64.Ops
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The values of the coefficients. -/
def c1Q : ℚ := 3911776933737095 / 9007199254740992
def c2Q : ℚ := -3911776933737095 / 18014398509481984
def c3Q : ℚ := 5215702578316127 / 36028797018963968
def c4Q : ℚ := -3911776933737095 / 36028797018963968

set_option maxRecDepth 8000 in
theorem c1_spec : Fin64 (f64w wC1) ∧ val (f64w wC1) = c1Q := of_decodes (by decide +kernel)
set_option maxRecDepth 8000 in
theorem c2_spec : Fin64 (f64w wC2) ∧ val (f64w wC2) = c2Q := of_decodes (by decide +kernel)
set_option maxRecDepth 8000 in
theorem c3_spec : Fin64 (f64w wC3) ∧ val (f64w wC3) = c3Q := of_decodes (by decide +kernel)
set_option maxRecDepth 8000 in
theorem c4_spec : Fin64 (f64w wC4) ∧ val (f64w wC4) = c4Q := of_decodes (by decide +kernel)

/-- The coefficients against `±R/i`, `R = 1/ln 10`. -/
theorem coeffs_near :
    |(c1Q : ℝ) - 1 / Real.log 10| ≤ 1 / 2 ^ 56 ∧
    |(c2Q : ℝ) + 1 / Real.log 10 / 2| ≤ 1 / 2 ^ 57 ∧
    |(c3Q : ℝ) - 1 / Real.log 10 / 3| ≤ 1 / 2 ^ 57 ∧
    |(c4Q : ℝ) + 1 / Real.log 10 / 4| ≤ 1 / 2 ^ 58 ∧
    (4342944819 / 10 ^ 10 : ℝ) ≤ 1 / Real.log 10 ∧ 1 / Real.log 10 ≤ 4342944820 / 10 ^ 10 := by
  have h := abs_le.1 invLn10_near
  unfold invLn10Q at h
  unfold c1Q c2Q c3Q c4Q
  push_cast at h ⊢
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith only [h.1, h.2]

/-- **The polynomial against `|log10(1 + t)|`** for `0 < |t| ≤ 2^-13`. -/
theorem tiny_real {t : ℝ} (ht0 : t ≠ 0) (ht : |t| ≤ 1 / 2 ^ 13) :
    abs (abs t * (c1Q + t * (c2Q + t * (c3Q + t * c4Q))) - abs (l10p1 t)) ≤ 1 / 2 / 2 ^ 52 * |t| ∧
      4342 / 10 ^ 4 * |t| ≤ |l10p1 t| := by
  obtain ⟨k1, k2, k3, k4, r1, r2⟩ := coeffs_near
  set R := 1 / Real.log 10 with hR
  set a := |t| with ha
  have ha0 : 0 < a := abs_pos.2 ht0
  have hlt : |t| < 1 := by linarith only [ht]
  have hT := Mathri.Real.log_one_add_taylor hlt 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hT
  norm_num at hT
  set Q := t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 with hQ
  replace hT : |Real.log (1 + t) - Q| ≤ a ^ 5 / (1 - a) := by
    rw [ha]; convert hT using 2; rw [hQ]; ring
  -- powers of `a`
  have a2 : a ^ 2 ≤ a / 2 ^ 13 := by nlinarith only [ha0, ht]
  have a3 : a ^ 3 ≤ a / 2 ^ 26 := by
    have : a ^ 3 = a * a ^ 2 := by ring
    rw [this]; nlinarith only [a2, ha0, ht]
  have a4 : a ^ 4 ≤ a / 2 ^ 39 := by
    have : a ^ 4 = a * a ^ 3 := by ring
    rw [this]; nlinarith only [a3, ha0, ht]
  have a5 : a ^ 5 ≤ a / 2 ^ 52 := by
    have : a ^ 5 = a * a ^ 4 := by ring
    rw [this]; nlinarith only [a4, ha0, ht]
  have hrem : a ^ 5 / (1 - a) ≤ (1 + 1 / 2 ^ 12) * (a / 2 ^ 52) := by
    rw [div_le_iff₀ (by linarith only [ht])]
    nlinarith only [a5, ha0, ht]
  -- `|t^k| = a^k`
  have p2 : |t ^ 2| = a ^ 2 := by rw [abs_pow]
  have p3 : |t ^ 3| = a ^ 3 := by rw [abs_pow]
  have p4 : |t ^ 4| = a ^ 4 := by rw [abs_pow]
  -- `t·P - R·Q`
  have eD : t * (c1Q + t * (c2Q + t * (c3Q + t * c4Q))) - R * Q =
      t * (c1Q - R) + t ^ 2 * (c2Q + R / 2) + t ^ 3 * (c3Q - R / 3) + t ^ 4 * (c4Q + R / 4) := by
    rw [hQ]; ring
  have d1 : |t * ((c1Q : ℝ) - R)| ≤ a * (1 / 2 ^ 56) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left k1 (abs_nonneg _)
  have d2 : |t ^ 2 * ((c2Q : ℝ) + R / 2)| ≤ a ^ 2 * (1 / 2 ^ 57) := by
    rw [abs_mul, p2]; exact mul_le_mul_of_nonneg_left k2 (by positivity)
  have d3 : |t ^ 3 * ((c3Q : ℝ) - R / 3)| ≤ a ^ 3 * (1 / 2 ^ 57) := by
    rw [abs_mul, p3]; exact mul_le_mul_of_nonneg_left k3 (by positivity)
  have d4 : |t ^ 4 * ((c4Q : ℝ) + R / 4)| ≤ a ^ 4 * (1 / 2 ^ 58) := by
    rw [abs_mul, p4]; exact mul_le_mul_of_nonneg_left k4 (by positivity)
  have hD : |t * (c1Q + t * (c2Q + t * (c3Q + t * c4Q))) - R * Q| ≤ a * (1 / 2 ^ 56) +
      a ^ 2 * (1 / 2 ^ 57) + a ^ 3 * (1 / 2 ^ 57) + a ^ 4 * (1 / 2 ^ 58) := by
    rw [eD]
    have := abs_add_le (t * ((c1Q : ℝ) - R) + t ^ 2 * (c2Q + R / 2) + t ^ 3 * (c3Q - R / 3))
      (t ^ 4 * (c4Q + R / 4))
    have := abs_add_le (t * ((c1Q : ℝ) - R) + t ^ 2 * (c2Q + R / 2)) (t ^ 3 * (c3Q - R / 3))
    have := abs_add_le (t * ((c1Q : ℝ) - R)) (t ^ 2 * (c2Q + R / 2))
    linarith only [d1, d2, d3, d4, this, ‹|t * ((c1Q : ℝ) - R) + t ^ 2 * (c2Q + R / 2) +
      t ^ 3 * (c3Q - R / 3)| ≤ _›, ‹|t * ((c1Q : ℝ) - R) + t ^ 2 * (c2Q + R / 2) +
      t ^ 3 * (c3Q - R / 3) + t ^ 4 * (c4Q + R / 4)| ≤ _›]
  have hRQ : |R * Q - R * Real.log (1 + t)| ≤ R * ((1 + 1 / 2 ^ 12) * (a / 2 ^ 52)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith only [r1]), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hT.trans hrem) (by linarith only [r1])
  -- the signs: `|t|·P - |l10p1 t| = ±(t·P - R·log(1 + t))`
  have hF : l10p1 t = Real.log (1 + t) * R := l10p1_eq t
  have key : abs (a * (c1Q + t * (c2Q + t * (c3Q + t * c4Q))) - abs (l10p1 t)) =
      |t * (c1Q + t * (c2Q + t * (c3Q + t * c4Q))) - R * Real.log (1 + t)| := by
    rw [hF]
    rcases lt_or_gt_of_ne ht0 with hn | hp
    · have hl : Real.log (1 + t) < 0 :=
        Real.log_neg (by linarith only [ht, hn, le_abs_self t, neg_abs_le t]) (by linarith only [hn])
      rw [ha, abs_of_neg hn, abs_of_neg (mul_neg_of_neg_of_pos hl (by linarith only [r1])),
        ← abs_neg]
      congr 1; ring
    · have hl : 0 < Real.log (1 + t) := Real.log_pos (by linarith only [hp])
      rw [ha, abs_of_pos hp, abs_of_pos (mul_pos hl (by linarith only [r1]))]
      congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [key]
    have t3 := abs_sub_le (t * (c1Q + t * (c2Q + t * (c3Q + t * c4Q)))) (R * Q)
      (R * Real.log (1 + t))
    have hRa : R * ((1 + 1 / 2 ^ 12) * (a / 2 ^ 52)) ≤ 4343 / 10 ^ 4 * (1 + 1 / 2 ^ 12) *
        (a / 2 ^ 52) := by nlinarith only [r2, ha0]
    nlinarith only [t3, hD, hRQ, hRa, a2, a3, a4, ha0]
  · -- `|log(1 + t)| ≥ a - a²/2 - a³/3 - a⁴/4 - a⁵/(1 - a)`
    rw [hF, abs_mul, abs_of_pos (by linarith only [r1] : (0 : ℝ) < R)]
    have hQa : a - a ^ 2 / 2 - a ^ 3 / 3 - a ^ 4 / 4 ≤ |Q| := by
      have e : Q = t * (1 - t / 2 + t ^ 2 / 3 - t ^ 3 / 4) := by rw [hQ]; ring
      rw [e, abs_mul]
      have hb : |t / 2 - t ^ 2 / 3 + t ^ 3 / 4| ≤ a / 2 + a ^ 2 / 3 + a ^ 3 / 4 := by
        have q1 : |t / 2| = a / 2 := by rw [abs_div, ← ha]; norm_num
        have q2 : |t ^ 2 / 3| = a ^ 2 / 3 := by rw [abs_div, p2]; norm_num
        have q3 : |t ^ 3 / 4| = a ^ 3 / 4 := by rw [abs_div, p3]; norm_num
        have s1 := abs_add_le (t / 2 - t ^ 2 / 3) (t ^ 3 / 4)
        have s2 := abs_sub (t / 2) (t ^ 2 / 3)
        linarith only [s1, s2, q1, q2, q3]
      have e2 : 1 - t / 2 + t ^ 2 / 3 - t ^ 3 / 4 = 1 - (t / 2 - t ^ 2 / 3 + t ^ 3 / 4) := by ring
      rw [e2]
      have h1 := abs_sub_abs_le_abs_sub 1 (t / 2 - t ^ 2 / 3 + t ^ 3 / 4)
      rw [abs_one] at h1
      have hpos : 0 ≤ 1 - (a / 2 + a ^ 2 / 3 + a ^ 3 / 4) := by nlinarith only [a2, a3, ht, ha0]
      have := mul_le_mul_of_nonneg_left (show 1 - (a / 2 + a ^ 2 / 3 + a ^ 3 / 4) ≤
        |1 - (t / 2 - t ^ 2 / 3 + t ^ 3 / 4)| by linarith only [h1, hb]) ha0.le
      nlinarith only [this]
    have hL : |Q| - (1 + 1 / 2 ^ 12) * (a / 2 ^ 52) ≤ |Real.log (1 + t)| := by
      have h1 := abs_sub_abs_le_abs_sub Q (Real.log (1 + t))
      have e : |Q - Real.log (1 + t)| = |Real.log (1 + t) - Q| := abs_sub_comm _ _
      linarith only [h1, e, hT, hrem]
    have hlow : 4342 / 10 ^ 4 * a ≤ 4342944819 / 10 ^ 10 * ((1 - 1 / 2 ^ 13) * a) := by
      nlinarith only [ha0]
    have hla : (1 - 1 / 2 ^ 13) * a ≤ |Real.log (1 + t)| := by
      nlinarith only [hL, hQa, a2, a3, a4, ha0]
    nlinarith only [hlow, hla, r1, ha0]

end Mathri.Log10p1
