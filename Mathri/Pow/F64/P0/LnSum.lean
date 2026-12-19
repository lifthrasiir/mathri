/-
The real-number step of `Mathri.Pow.F64.Ln.pfBody_ok`: the error of `H + L` against `log(z·R) + log 2·(s0 + Ll)`
from the errors of the parts (`pf_sum`).
-/
module

public import Mathri.Real.Log2
import Mathri.Pow.F64.P0.LnLo
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.F64

set_option exponentiation.threshold 2000

/-- The final error, on real numbers. -/
theorem pf_sum {S Λ w ζ X κ Ah Al t2 e1 hi e2 lo H L1 L lg q2 q2h : ℝ}
    (hκ : 6931 / 10000 ≤ κ) (hX : w + ζ = X)
    (hq : |S * (q2 - κ)| ≤ |S| / 2 ^ 110) (hqh : |Λ * (q2h - κ)| ≤ |Λ| / 2 ^ 55)
    (hal : |Ah + Al - (S * q2 + Λ * q2h)| ≤ |S| / 2 ^ 104 + |Λ| / 2 ^ 51 + 1 / 2 ^ 196)
    (bal : |Al| ≤ |S| / 2 ^ 52 + |Λ| + 1 / 2 ^ 190)
    (bAh : |Ah| ≤ |S| * (6933 / 10000) + 1 / 2 ^ 200)
    (he1 : e1 = Ah + w - t2) (et2 : |t2 - (Ah + w)| ≤ |Ah + w| / 2 ^ 53 + 1 / 2 ^ 200)
    (hsq : w ^ 2 ≤ |w| / 255)
    (ehi : |hi - (t2 - w ^ 2 / 2)| ≤ |t2 - w ^ 2 / 2| / 2 ^ 53 + 1 / 2 ^ 200)
    (ehe : |hi + e2 - (t2 - w ^ 2 / 2)| ≤ |t2 - w ^ 2 / 2| / 2 ^ 105 + 1 / 2 ^ 199)
    (be2 : |e2| ≤ |t2 - w ^ 2 / 2| * (1 / 2 ^ 53 + 1 / 2 ^ 104) + 1 / 2 ^ 198)
    (elo : |lo - (lg + Al + e1)| ≤ |w| / 2 ^ 67 + |ζ| / 2 ^ 50 + (|Al| + |e1|) / 2 ^ 51 + 1 / 2 ^ 190)
    (blo : |lo| ≤ |w| / 2 ^ 15 + 2 * |ζ| + 2 * (|Al| + |e1|) + 1 / 2 ^ 190)
    (eH : |H - (hi + lo)| ≤ |hi + lo| / 2 ^ 53 + 1 / 2 ^ 200) (hL1 : L1 = hi + lo - H)
    (eL : |L - (L1 + e2)| ≤ |L1 + e2| / 2 ^ 53 + 1 / 2 ^ 200)
    (elg : |Real.log (1 + w + ζ) - (w - w ^ 2 / 2 + lg)| ≤ |w| / 2 ^ 67 + |ζ| / 2 ^ 50) :
    |H + L - (κ * (S + Λ) + Real.log (1 + X))| ≤
        κ * (1 / 2 ^ 65 * |X| + |ζ| / 2 ^ 48 + |S| / 2 ^ 96 + |Λ| / 2 ^ 48 + 1 / 2 ^ 188) ∧
      |L| ≤ κ * (1 / 2 * |S| / 2 ^ 50 + 1 / 2 ^ 50 * |X| + 1 / 2 ^ 49 * |ζ| + 1 / 2 ^ 49 * |Λ| + 1 / 2 ^ 180) := by
  have hS := abs_nonneg S
  have hΛ := abs_nonneg Λ
  have hW := abs_nonneg w
  have hZ := abs_nonneg ζ
  have hXa := abs_nonneg X
  have hwX : |w| ≤ |X| + |ζ| := by
    rw [show w = X - ζ by linarith only [hX]]; exact abs_sub _ _
  -- magnitudes
  have hAw : |Ah + w| ≤ |S| * (6933 / 10000) + |w| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [bAh])
  have hb1 : |e1| ≤ |Ah + w| / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [he1, show Ah + w - t2 = -(t2 - (Ah + w)) by ring, abs_neg]; exact et2
  have ht2 : |t2| ≤ |Ah + w| * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub et2; linarith only [this]
  have hQ : |t2 - w ^ 2 / 2| ≤ |t2| + |w| / 510 := by
    have := abs_sub t2 (w ^ 2 / 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ 2 / 2)] at this; linarith only [this, hsq]
  have hhi : |hi| ≤ |t2 - w ^ 2 / 2| * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ehi; linarith only [this]
  have hhl := abs_add_le hi lo
  have hL1b : |L1| ≤ |hi + lo| / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [hL1, show hi + lo - H = -(H - (hi + lo)) by ring, abs_neg]; exact eH
  -- the error
  subst hL1 he1 hX
  have e : H + L - (κ * (S + Λ) + Real.log (1 + (w + ζ))) =
      (L - ((hi + lo - H) + e2)) + (hi + e2 - (t2 - w ^ 2 / 2)) +
        (lo - (lg + Al + (Ah + w - t2))) + (Ah + Al - (S * q2 + Λ * q2h)) + S * (q2 - κ) +
        (Λ * (q2h - κ) - (Real.log (1 + w + ζ) - (w - w ^ 2 / 2 + lg))) := by
    rw [show (1 : ℝ) + (w + ζ) = 1 + w + ζ by ring]; ring
  have hk1 : κ * (1 / 2 ^ 65 * |w + ζ| + |ζ| / 2 ^ 48 + |S| / 2 ^ 96 + |Λ| / 2 ^ 48 + 1 / 2 ^ 188) ≥
      6931 / 10000 * (1 / 2 ^ 65 * |w + ζ| + |ζ| / 2 ^ 48 + |S| / 2 ^ 96 + |Λ| / 2 ^ 48 +
        1 / 2 ^ 188) :=
    mul_le_mul_of_nonneg_right hκ (by positivity)
  have hk2 : κ * (1 / 2 * |S| / 2 ^ 50 + 1 / 2 ^ 50 * |w + ζ| + 1 / 2 ^ 49 * |ζ| + 1 / 2 ^ 49 * |Λ| + 1 / 2 ^ 180) ≥
      6931 / 10000 * (1 / 2 * |S| / 2 ^ 50 + 1 / 2 ^ 50 * |w + ζ| + 1 / 2 ^ 49 * |ζ| + 1 / 2 ^ 49 * |Λ| + 1 / 2 ^ 180) :=
    mul_le_mul_of_nonneg_right hκ (by positivity)
  have hLe' := abs_add_le (hi + lo - H) e2
  have hLb' : |L| ≤ |hi + lo - H + e2| * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eL; linarith only [this]
  refine ⟨?_, ?_⟩
  · rw [e]
    have a2 := abs_add6 (L - ((hi + lo - H) + e2)) (hi + e2 - (t2 - w ^ 2 / 2))
      (lo - (lg + Al + (Ah + w - t2))) (Ah + Al - (S * q2 + Λ * q2h)) (S * (q2 - κ))
      (Λ * (q2h - κ) - (Real.log (1 + w + ζ) - (w - w ^ 2 / 2 + lg)))
    have a3 := abs_sub (Λ * (q2h - κ)) (Real.log (1 + w + ζ) - (w - w ^ 2 / 2 + lg))
    linarith only [a2, a3, eL, hLe', hL1b, eH, ehe, elo, hal, hq, hqh, elg, be2, hhl, hhi, blo,
      hQ, ht2, hAw, hb1, bal, hwX, hk1, hS, hΛ, hW, hZ, hXa]
  · linarith only [hLb', hLe', hL1b, be2, hhl, hhi, blo, hQ, ht2, hAw, hb1, bal, hwX, hk2, hS, hΛ,
      hW, hZ, hXa]

end Mathri.Pow.F64.Ln
