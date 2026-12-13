/-
The table branch of the binary64 `atan` fast-path core (`Mathri.Atan.a64K2B`) on real numbers,
from the specifications of its steps (`k2B_real`): with `q = x + ℓ` and
`arctan q = arctan t + arctan((q - t)/(1 + q·t))`, `H + L` is `arctan q` within `2^-68·arctan q`
(`Mathri.Atan.k2B_err`, `Mathri.Atan.k2B_fin`), and `|L| ≤ 2^-14·arctan q`.
-/
module

public import Mathri.Atan.F64.CR.FastKerBE
import Mathri.Atan.F64.CR.FastKerBR

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

set_option maxHeartbeats 400000 in
/-- **The error of the table branch**, on real numbers. -/
theorem k2B_real {x l t Th Tl n hh hl c H s2 r1 r2 L : ℝ} (hx0 : 129 / 32768 ≤ x)
    (hx1 : x ≤ 1) (hlx : |l| ≤ x / 2 ^ 50) (hxt : |x - t| ≤ x / 2 ^ 7) (ht1 : t ≤ 1)
    (hTab : |Th + Tl - Real.arctan t| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hTh : Th ≤ 1) (hn : n = x - t)
    (h1 : |hh| ≤ |n + l| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194)
    (hQN : |(n + l) / (1 + (x + l) * t)| ≤ |n + l|)
    (h2 : |hh - (n + l) / (1 + (x + l) * t)| ≤ |n + l| * (30 / 2 ^ 54) + 1 / 2 ^ 194)
    (h3 : |hh + hl - (n + l) / (1 + (x + l) * t)| ≤ |n + l| / 2 ^ 70 + |l| / 2 ^ 47 + 1 / 2 ^ 180)
    (hc : |c - (Real.arctan hh - hh)| ≤ |hh| * (hh * hh) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |hh| * (hh * hh) * (3335 / 10000) + 1 / 2 ^ 190)
    (hs : H + s2 = Th + hh) (hs2 : |s2| ≤ 1 / 2 ^ 52)
    (e1 : |r1 - (hl + c)| ≤ u * |hl + c| + η) (e2 : |r2 - (Tl + r1)| ≤ u * |Tl + r1| + η)
    (e3 : |L - (s2 + r2)| ≤ u * |s2 + r2| + η) :
    |H + L - Real.arctan (x + l)| ≤ Real.arctan (x + l) / 2 ^ 68 ∧
      |L| ≤ Real.arctan (x + l) / 2 ^ 14 := by
  have hl' := abs_le.1 hlx
  have hxt' := abs_le.1 hxt
  have hq0 : 0 < x + l := by linarith only [hl'.1, hx0]
  have ht0 : 0 < t := by linarith only [hxt'.2, hx0]
  have hθ0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 ht0.le
  have hθ1 : Real.arctan t ≤ 1 := by
    have := Mathri.Real.arctan_le_pi_div_four ht1
    have := Real.pi_lt_d2
    linarith
  -- `arctan q = arctan t + arctan Q`
  have hsub := Mathri.Real.arctan_sub_eq (q := x + l) (t := t) (by
    have := mul_pos hq0 ht0; linarith only [this])
  rw [show x + l - t = n + l by rw [hn]; ring] at hsub
  set B := (x + l) * ((1 + 1 / 2 ^ 40) / 2 ^ 7) with hB
  clear_value B
  have hNB : |n + l| ≤ B := by
    rw [hn, hB]
    refine (abs_add_le _ _).trans ?_
    linarith only [hxt, hlx, hl'.1, hx0]
  obtain ⟨hE, hL⟩ := k2B_err hx0 hx1 hlx hB hNB hQN hθ1 hTab hTl hTh h1 h2 h3 hc hcb hs hs2 e1 e2
    e3
  rw [show Real.arctan t + Real.arctan ((n + l) / (1 + (x + l) * t)) = Real.arctan (x + l) by
    rw [← hsub]; ring] at hE
  have hA := Mathri.Real.div_one_add_sq_le_arctan hq0.le
  refine ⟨k2B_fin hq0 (by linarith only [hl'.2, hx1]) hA hB hE, ?_⟩
  -- `|L| ≤ 2^-14·arctan q`: `B³ ≤ 2^-20·q`, `arctan q ≥ q/3`
  have hB1 : B ≤ 1 / 127 := by rw [hB]; linarith only [hl'.2, hx1]
  have hBp : 0 ≤ B := by rw [hB]; positivity
  have hB3 : B * B * B ≤ (x + l) / 2 ^ 20 := by
    have k1 := mul_le_mul hB1 hB1 hBp (by norm_num)
    have k2 := mul_le_mul_of_nonneg_left k1 hBp
    rw [hB] at k2 ⊢
    nlinarith only [k2, hq0]
  have hq2 : (x + l) ^ 2 ≤ 2 := by nlinarith only [hl'.2, hx1, hq0]
  have hA2 : (x + l) / 3 ≤ Real.arctan (x + l) := by
    refine le_trans ?_ hA
    exact div_le_div_of_nonneg_left hq0.le (by positivity) (by linarith only [hq2])
  linarith only [hL, hB3, hA2, hq0, hx0, hl'.1]

end Mathri.Atan
