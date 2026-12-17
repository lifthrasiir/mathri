/-
The double word of the exp path of the binary64 `expm1` on floats (`emExpPair`): for
`0 ≤ B ≤ A` with `A ∈ [1/4, 2^56]`, `s = RN(A - B)` and `l = RN((A - s - B) + F)`, where
`A - s - B` is exact (Fast2Sum, `Mathri.Sinh.shErr_spec`), and the width `w = A·2^-62` meet
what Ziv's test needs (`Mathri.Expm1.emZiv_spec`), given `A - B + F` within `44·2^-69·T` of `Y`.
-/
module

public import Mathri.Expm1.F64.Fn
public import Mathri.Expm1.F64.ExpCore
import Mathri.Expm1.F64.Horner
import Mathri.Expm1.F64.Poly
import Mathri.Sinh.F64.SinhKernel
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 10000 in
theorem wK62_spec : Fin64 (d64 wK62) ∧ val (d64 wK62) = 2 ^ (-62 : ℤ) := by
  have := of_decodes (w := wK62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- What the exp path hands to Ziv's test: `s`, `l` and `w` around `Y`. -/
def PairOK (s l w : Binary64) (Y : ℝ) : Prop :=
  ∃ δ : ℝ, Fin64 s ∧ Fin64 l ∧ Fin64 w ∧ |val s + val l - Y| ≤ δ ∧
    δ + (|val l| + val w) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val w ∧ 0 ≤ val w ∧ val w ≤ 1 ∧
    |val l| ≤ 2 ^ 50 ∧ |val s| ≤ 2 ^ 60

set_option maxRecDepth 10000 in
/-- **The exp path's double word.** -/
theorem emExpPair {A B F : Binary64} {T Y : ℝ} (fA : Fin64 A) (fB : Fin64 B) (fF : Fin64 F)
    (hA4 : 1 / 4 ≤ val A) (hA56 : val A ≤ 2 ^ 56) (hB0 : 0 ≤ val B) (hBA : val B ≤ val A)
    (hT : T ≤ val A * (1 + 1 / 2 ^ 10))
    (hD : |val A - val B + val F - Y| ≤ 44 / 2 ^ 69 * T + 1 / 2 ^ 200)
    (hF : |val F| ≤ T / 2 ^ 12) :
    PairOK (A - B) (A - (A - B) - B + F) (A * d64 wK62) Y ∧
      val (A * d64 wK62) = val A / 2 ^ 62 := by
  -- `s`
  have hAB : |val A - val B| ≤ val A := by
    rw [abs_of_nonneg (by linarith only [hBA])]; linarith only [hB0]
  have hA0 : 0 < val A := by linarith only [hA4]
  have b56 : (2 : ℝ) ^ 56 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 56 = 2 ^ (56 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fs : Fin64 (A - B) := sub_fin fA fB (hAB.trans (hA56.trans b56))
  have vs := sub_val fs
  -- `e = A - s - B`, exactly
  obtain ⟨fe, ve⟩ := Mathri.Sinh.shErr_spec fA fB fs vs hB0 hBA hA4
    (hA56.trans (by
      rw [show (2 : ℝ) ^ 56 = 2 ^ (56 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have es := roundAt_err (val A - val B)
  rw [← vs] at es
  have es' := rnb es hAB
  have heb : |val (A - (A - B) - B)| ≤ val A / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [ve, show val A - val B - val (A - B) = -(val (A - B) - (val A - val B)) by ring, abs_neg]
    exact es'
  -- `l`
  have hz : |val (A - (A - B) - B) + val F| ≤ val A / 2 ^ 53 + T / 2 ^ 12 + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [heb, hF])
  have fl : Fin64 (A - (A - B) - B + F) := add_fin fe fF (hz.trans (by
    refine le_trans ?_ b56; linarith only [hA56, hT, hA0]))
  have el := roundAt_err (val (A - (A - B) - B) + val F)
  rw [← add_val fl] at el
  have el' := rnb el hz
  -- `w`
  obtain ⟨fK, vK⟩ := wK62_spec
  have e62 : (2 : ℝ) ^ (-62 : ℤ) = 1 / 2 ^ 62 := by norm_num
  obtain ⟨fw, vw⟩ := mul_pow2 fA fK vK
    (m1022 (by rw [abs_of_pos hA0]; linarith only [hA4]))
    (m1022 (by rw [e62, abs_of_pos (by positivity)]; linarith only [hA4]))
    (le1023 (by rw [e62, abs_of_pos (by positivity)]; linarith only [hA56]))
  rw [e62, mul_one_div] at vw
  obtain ⟨k1, k2, k3, k4, k5⟩ := em_exp_core (A := val A) (B := val B) (F := val F)
    (S := val (A - B)) (e := val (A - (A - B) - B)) (l := val (A - (A - B) - B + F)) (T := T)
    (Y := Y) (W := val (A * d64 wK62)) hA4 hA56 hT hD ve heb hF el' vw
  have hsb := rn_abs (val A - val B)
  rw [← vs] at hsb
  exact ⟨⟨_, fs, fl, fw, k1, k2, k4, k5, k3, by linarith only [hsb, hAB, hA56]⟩, vw⟩

end Mathri.Expm1
