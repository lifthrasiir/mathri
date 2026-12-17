/-
The error analysis of the exp path of the binary64 `expm1` on real numbers (`em_exp_core`): with
`A ≥ B ≥ 0` the two terms of the difference (`th`, `2^-ie` for `x > 0`; `2^-ie`, `th` for `x < 0`),
`F` the low part, `s = RN(A - B)`, `e = A - B - s` exactly and `l = RN(e + F)`, the pair `(s, l)`
lies within `δ ≈ 0.47·2^-62·A` of the target, and the width `A·2^-62` covers `δ` and the
roundings of Ziv's test.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Expm1

/-- `δ` of the exp path. -/
noncomputable def emExpD (A T : ℝ) : ℝ :=
  44 / 2 ^ 69 * T + 1 / 2 ^ 200 + (A / 2 ^ 53 + T / 2 ^ 12 + 1 / 2 ^ 200) / 2 ^ 53 + 1 / 2 ^ 200

/-- **The error analysis of the exp path.** -/
theorem em_exp_core {A B F S e l T Y W : ℝ} (hA4 : 1 / 4 ≤ A) (hA56 : A ≤ 2 ^ 56)
    (hT : T ≤ A * (1 + 1 / 2 ^ 10))
    (hD : |A - B + F - Y| ≤ 44 / 2 ^ 69 * T + 1 / 2 ^ 200)
    (he : e = A - B - S) (heb : |e| ≤ A / 2 ^ 53 + 1 / 2 ^ 200) (hF : |F| ≤ T / 2 ^ 12)
    (hl : |l - (e + F)| ≤ (A / 2 ^ 53 + T / 2 ^ 12 + 1 / 2 ^ 200) / 2 ^ 53 + 1 / 2 ^ 200)
    (hW : W = A / 2 ^ 62) :
    |S + l - Y| ≤ emExpD A T ∧ emExpD A T + (|l| + W) / 2 ^ 53 + 1 / 2 ^ 200 ≤ W ∧
      |l| ≤ 2 ^ 50 ∧ 0 ≤ W ∧ W ≤ 1 := by
  unfold emExpD
  have hd : S + l - Y = (A - B + F - Y) + (l - (e + F)) := by rw [he]; ring
  have k1 : |S + l - Y| ≤ |A - B + F - Y| + |l - (e + F)| := by rw [hd]; exact abs_add_le _ _
  have k2 : |l| ≤ |l - (e + F)| + |e| + |F| := by
    have := abs_add_three (l - (e + F)) e F
    rwa [show l - (e + F) + e + F = l by ring] at this
  refine ⟨by linarith only [k1, hD, hl], ?_, ?_, ?_, ?_⟩
  · rw [hW]; linarith only [k2, hl, heb, hF, hT, hA4]
  · linarith only [k2, hl, heb, hF, hT, hA56]
  · rw [hW]; linarith only [hA4]
  · rw [hW]; linarith only [hA56]

end Mathri.Expm1
