/-
The error of the table branch of the binary64 `atan` fast-path core (`Mathri.Atan.a64K2B`) on
real numbers. With `q = x + ℓ`, `N = x - t + ℓ` and `Q = N/(1 + q·t)`, so that
`arctan q = arctan t + arctan Q`, and `B = (1 + 2^-40)·2^-7·q ≥ |N|`:

* `k2B_pre`: the table entry `Th ≈ arctan t` is in `[2^-100, 1]`, `|hh| ≤ Th/4` (Fast2Sum
  applies) and `0 < Th + hh ≤ 51/64`;
* `atan_lip_small`: `arctan` is `(1 + 2^-11)`-Lipschitz near `0`;
* `k2B_fin`: an error within `42·2^-54·B³ + 2^-76·q` (`Mathri.Atan.k2B_err`, in `FastKerBE`) is
  within `2^-68·arctan q`, since `arctan q ≥ q/(1 + q²)` (about `0.66·2^-68·arctan q` at `q = 1`).
-/
module

import Mathri.Atan.F64.CR.FastKerE
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The table entry and the Fast2Sum precondition. -/
theorem k2B_pre {x l t Th Tl hh N : ℝ} (hx0 : 129 / 32768 ≤ x) (hx1 : x ≤ 1) (hl : |l| ≤ x / 2 ^ 50)
    (hxt : |x - t| ≤ x / 2 ^ 7) (ht1 : t ≤ 1)
    (hTab : |Th + Tl - Real.arctan t| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hN : N = x - t + l) (h1 : |hh| ≤ |N| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194) :
    1 / 2 ^ 100 ≤ Th ∧ Th ≤ 1 ∧ |hh| ≤ Th / 4 ∧ 0 < Th + hh ∧ Th + hh ≤ 51 / 64 := by
  have hxt' := abs_le.1 hxt
  have ht0 : 0 < t := by linarith only [hxt'.2, hx0]
  have hθ0 : t / 2 ≤ Real.arctan t := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan ht0.le)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    nlinarith only [this, ht0]
  have hθ1 : Real.arctan t ≤ 7854 / 10000 := by
    have := Mathri.Real.arctan_le_pi_div_four ht1
    have := Real.pi_lt_d4
    linarith
  have hT := abs_le.1 hTab
  have hTl' := abs_le.1 hTl
  have hTh0 : Real.arctan t * (99 / 100) ≤ Th := by
    linarith only [hT.1, hTl'.2, hθ0, ht0]
  have hTh1 : Th ≤ 7855 / 10000 := by linarith only [hT.2, hTl'.1, hθ1, hθ0, ht0]
  have hN1 : |N| ≤ x / 2 ^ 7 + x / 2 ^ 50 := by
    rw [hN]; exact (abs_add_le _ _).trans (by linarith only [hxt, hl])
  have hhh : |hh| ≤ x / 127 := by linarith only [h1, hN1, hx0]
  have hh' := abs_le.1 hhh
  refine ⟨by linarith only [hTh0, hθ0, hxt'.2, hx0], by linarith only [hTh1], ?_, ?_, ?_⟩
  · linarith only [hhh, hTh0, hθ0, hxt'.2, hx0]
  · linarith only [hh'.1, hTh0, hθ0, hxt'.2, hx0]
  · linarith only [hh'.2, hTh1, hx1]

/-- `arctan` moves by at most `(1 + 2^-11)·|a - b|` between small `a`, `b`. -/
theorem atan_lip_small {a b : ℝ} (ha : |a| ≤ 1 / 64) (hb : |b| ≤ 1 / 64) :
    |Real.arctan a - Real.arctan b| ≤ |a - b| * (1 + 1 / 2 ^ 11) := by
  have hab : |a * b| ≤ 1 / 64 * (1 / 64) := pm ha hb
  have hab' := abs_le.1 hab
  refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hab'.1])).trans ?_
  rw [div_le_iff₀ (by linarith only [hab'.1])]
  have := mul_le_mul_of_nonneg_left
    (show (1 : ℝ) ≤ (1 + 1 / 2 ^ 11) * (1 + a * b) by nlinarith only [hab'.1]) (abs_nonneg (a - b))
  linarith only [this]

/-- From `E ≤ 42·2^-54·B³ + 2^-76·q` to `E ≤ 2^-68·arctan q`, as `arctan q ≥ q/(1 + q²)`. -/
theorem k2B_fin {q A B E : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 + 1 / 2 ^ 49) (hA : q / (1 + q ^ 2) ≤ A)
    (hB : B = q * ((1 + 1 / 2 ^ 40) / 2 ^ 7)) (hE : E ≤ B * B * B * (42 / 2 ^ 54) + q / 2 ^ 76) :
    E ≤ A / 2 ^ 68 := by
  have hs1 : q * q ≤ 1 + 1 / 2 ^ 47 := by nlinarith only [hq0, hq1]
  have hs0 : 0 ≤ q * q := by positivity
  set K := q * q * (42 * (1 + 1 / 2 ^ 38) / 2 ^ 75) + 1 / 2 ^ 76 with hK
  have hK0 : 0 ≤ K := by positivity
  have hE' : E ≤ q * K := by
    have e : B * B * B = q * q * q * ((1 + 1 / 2 ^ 40) / 2 ^ 7) ^ 3 := by rw [hB]; ring
    have hn : ((1 + 1 / 2 ^ 40) / 2 ^ 7 : ℝ) ^ 3 * (42 / 2 ^ 54) ≤ 42 * (1 + 1 / 2 ^ 38) / 2 ^ 75 := by
      norm_num
    have hq3 : 0 ≤ q * q * q := by positivity
    have := mul_le_mul_of_nonneg_left hn hq3
    rw [hK]
    nlinarith only [hE, e, this, hq0]
  have hqA : q ≤ A * (1 + q * q) := by
    rw [div_le_iff₀ (by positivity), sq] at hA; exact hA
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have h1 : q * K ≤ A * (1 + q * q) * K := mul_le_mul_of_nonneg_right hqA hK0
  have hK1 : K ≤ (1 + 1 / 2 ^ 47) * (42 * (1 + 1 / 2 ^ 38) / 2 ^ 75) + 1 / 2 ^ 76 := by
    rw [hK]; nlinarith only [hs1]
  have h2 : (1 + q * q) * K ≤ (2 + 1 / 2 ^ 47) * ((1 + 1 / 2 ^ 47) * (42 * (1 + 1 / 2 ^ 38) / 2 ^ 75) +
      1 / 2 ^ 76) := mul_le_mul (by linarith only [hs1]) hK1 hK0 (by norm_num)
  have h3 : A * ((1 + q * q) * K) ≤ A * ((2 + 1 / 2 ^ 47) * ((1 + 1 / 2 ^ 47) *
      (42 * (1 + 1 / 2 ^ 38) / 2 ^ 75) + 1 / 2 ^ 76)) := mul_le_mul_of_nonneg_left h2 hA0
  have hn : (2 + 1 / 2 ^ 47 : ℝ) * ((1 + 1 / 2 ^ 47) * (42 * (1 + 1 / 2 ^ 38) / 2 ^ 75) +
      1 / 2 ^ 76) ≤ 1 / 2 ^ 68 := by norm_num
  have h4 := mul_le_mul_of_nonneg_left hn hA0
  have e : A * (1 + q * q) * K = A * ((1 + q * q) * K) := by ring
  linarith only [hE', h1, h3, h4, e]

end Mathri.Atan
