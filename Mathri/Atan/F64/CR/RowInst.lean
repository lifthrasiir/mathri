/-
What the two-stage binary64 `asin`, `acos`, `asinpi`, `acospi` ask of their words (`RkInst`), for
`κ = 1` or `1/π`: the rows approximate `κ·arcsin(z)/z` at `z² = j/128 + t` (from `rowOK`, by
`rk_row`), and the constants are `κ·π/2` and `κ·π` as double-doubles.
-/
module

public import Mathri.Atan.F64.CR.RowFn
public import Mathri.Atan.F64.CR.RowChk
import Mathri.Atan.F64.CR.SqApprox

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sinh Mathri.Atan.F64.CR.SqData FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What a row gives. -/
def RkRow (T : List (BitVec 64)) (κ : ℝ) (j : ℕ) : Prop :=
  ∃ c0 c1 c2 c3 c4 c5 c6 c7 q d : ℝ,
    (∀ i, i < 8 → Fin64 (d64 (T.getD (8 * j + i) 0).toNat) ∧
      val (d64 (T.getD (8 * j + i) 0).toNat) = [c0, c1, c2, c3, c4, c5, c6, c7].getD i 0) ∧
    (∀ z t : ℝ, 0 < z → z ≤ 1 / 2 → |t| ≤ 1 / 2 ^ 8 → (j : ℝ) / 128 + t = z * z →
      |κ * (Real.arcsin z / z) -
        (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))))| ≤
        κ * (31 / 100 / 2 ^ 61)) ∧
    0 ≤ c0 ∧ c0 ≤ 1078 / 1000 * κ ∧ |c1| ≤ 1 / 2 ^ 53 ∧ |c4| ≤ q ∧ |c5| ≤ q ∧ |c6| ≤ q ∧ |c7| ≤ q ∧
    |c2| + |c3| / 2 ^ 8 + 1 / 2 ^ 15 ≤ q ∧ |c2| + |c3| / 2 ^ 7 + 1 / 2 ^ 13 ≤ d ∧
    q ≤ 2156 / 10000 * κ ∧ d ≤ 2170 / 10000 * κ ∧ |c3| ≤ 1

structure RkInst (W : RkW) (κ : ℝ) : Prop where
  κ0 : 3 / 10 ≤ κ
  κ1 : κ ≤ 1
  len : W.T.length = 512
  row : ∀ j, j ≤ 32 → RkRow W.T κ j
  ch : Fin64 (d64 W.wCh)
  cl : Fin64 (d64 W.wCl)
  dh : Fin64 (d64 W.wDh)
  dl : Fin64 (d64 W.wDl)
  hC : |val (d64 W.wCh) + val (d64 W.wCl) - κ * (Real.pi / 2)| ≤ 1 / 2 ^ 90
  hCl : |val (d64 W.wCl)| ≤ 1 / 2 ^ 50
  hD : |val (d64 W.wDh) + val (d64 W.wDl) - κ * Real.pi| ≤ 1 / 2 ^ 90
  hDl : |val (d64 W.wDl)| ≤ 1 / 2 ^ 50

/-- **A row**, from its check. -/
theorem rk_row {k B : ℤ} {q d : ℚ} {T : List (BitVec 64)} {j : ℕ} {κ : ℝ} (hj : j ≤ 32)
    (h : rowOK k B q d T j = true) (hκ0 : 3 / 10 ≤ κ) (hκ1 : κ ≤ 1)
    (hk : |(k : ℝ) / 2 ^ 131 - κ| ≤ 1 / 2 ^ 100) (hB : (B : ℝ) / 2 ^ 456 ≤ κ * (30 / 100 / 2 ^ 61))
    (hq : (q : ℝ) ≤ 2156 / 10000 * κ) (hd : (d : ℝ) ≤ 2170 / 10000 * κ) : RkRow T κ j := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hf, hE, h0, h0', h1, h3, h4, h5, h6, h7, h8, h9⟩ :=
    row_spec hj h
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, q, d, hf, fun z t hz0 hz1 ht hw => ?_, h0,
    by linarith only [h0', hq], h1, h4, h5, h6, h7, h8, h9, hq, hd, by linarith only [h3, hq, hκ1]⟩
  have hw0 : 0 ≤ z * z := mul_self_nonneg z
  have hw1 : z * z ≤ 1 / 4 := by nlinarith only [hz0, hz1]
  have hr := hE t ht (by rw [hw]; exact hw0) (by rw [hw]; exact hw1)
  rw [hw] at hr
  have ha := sqCr_approx (z := z) (by rw [abs_of_pos hz0]; exact hz1)
  have hP := sqCrP_le hw0 hw1
  rw [sq] at ha
  set P := hb sqCrP (z * z)
  rw [abs_of_pos hz0] at ha
  have ha' : |Real.arcsin z / z - (1 + z * z * P)| ≤ 101 / 100 / 2 ^ 68 := by
    rw [show Real.arcsin z / z - (1 + z * z * P) = (Real.arcsin z - (z + z ^ 3 * P)) / z by
      field_simp, abs_div, abs_of_pos hz0, div_le_iff₀ hz0]
    exact ha
  have b1 : |1 + z * z * P| ≤ 2 := by
    have := abs_add_le 1 (z * z * P)
    have h2 := pm (abs_of_nonneg hw0).le hP
    rw [abs_one] at this
    nlinarith only [this, h2, hw1]
  have hκa : |κ| ≤ κ := (abs_of_pos (by linarith only [hκ0])).le
  have e1 := pm hκa ha'
  have e2 := pm hk b1
  rw [show κ * (Real.arcsin z / z) -
      (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))) =
    κ * (Real.arcsin z / z - (1 + z * z * P)) - ((k : ℝ) / 2 ^ 131 - κ) * (1 + z * z * P) +
      ((k : ℝ) / 2 ^ 131 * (1 + z * z * P) -
        (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7))))))) by ring]
  have k1 := abs_add_le (κ * (Real.arcsin z / z - (1 + z * z * P)) -
    ((k : ℝ) / 2 ^ 131 - κ) * (1 + z * z * P)) ((k : ℝ) / 2 ^ 131 * (1 + z * z * P) -
        (c0 + c1 + t * (c2 + t * (c3 + t * (c4 + t * (c5 + t * (c6 + t * c7)))))))
  have k2 := abs_sub (κ * (Real.arcsin z / z - (1 + z * z * P)))
    (((k : ℝ) / 2 ^ 131 - κ) * (1 + z * z * P))
  linarith only [k1, k2, e1, e2, hr, hB, hκ0]

end Mathri.Atan
