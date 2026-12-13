/-
What the word program of the binary64 `acosh_cr`'s accurate path needs of the input (`AcCRPre`), and
that every finite `x ≥ 1 + 2^-52` meets it (`acCRPre_of`): the exponent field at `1023` or above,
`2^320 ≤ W < 2^380`, `2^376 ≤ V < 2^381`, `wf ≤ 2^184` (`|w| ≤ 2^-8`), `S2 ≤ S1`, and `T' ≥ 2^194`.
What the accurate path promises, on the word of `x`: `AcCRAccSpec`.
-/
module

public import Mathri.Asinh.F64.CR.AcoshAccSpec
public import Mathri.Asinh.F64.CR.LinPre
import Mathri.Atan.F64.SpecWord
import Mathri.Asinh.F64.AcoshCore

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Atan Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- What the accurate path promises, on the word of `x`. -/
def AcCRAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 + 1 / 2 ^ 52 ≤ val x →
    Fin64 (acc (F64.bits64 x)) ∧
      val (acc (F64.bits64 x)) = Model.roundAt fmt (Real.arcosh (val x))

/-- What the word program needs of the word `w`. -/
def AcCRPre (DA : ArcAccData) (D : L64AccData) (w : ℕ) : Prop :=
  1023 ≤ arcE w ∧ 2 ^ 320 ≤ acCRW w ∧ acCRW w < 2 ^ 380 ∧ 2 ^ 376 ≤ acCRV DA w ∧
    acCRV DA w < 2 ^ 381 ∧ asWf (asP D (acCRV DA w)) ≤ 2 ^ 184 ∧
    (asLogV D (2 * asEa w) (acCRV DA w)).2 ≤ (asLogV D (2 * asEa w) (acCRV DA w)).1 ∧
    2 ^ 194 ≤ acCRTo DA D w

/-- **Every finite `x ≥ 1 + 2^-52` meets `AcCRPre`.** -/
theorem acCRPre_of {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (h1 : 1 + 1 / 2 ^ 52 ≤ val x) : AcCRPre DA D (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨w1, w2, r1, r2, -⟩ := acCRV_word hDA hx h1
  obtain ⟨hS, hT, -⟩ := acCRTo_core hI hD hDA hx h1
  refine ⟨acCRE_ge hx (by linarith only [h1]), w1, w2, by omega, r2, asWf_le hI hD (by omega) r2, hS, ?_⟩
  have hY26 : 1 / 2 ^ 26 ≤ Real.arcosh (val x) := arcosh_ge h1
  have h1' := (abs_le.1 hT).1
  have h2 : (2 : ℝ) ^ 194 ≤ acCRTo DA D (ExecFloat.Binary.toNatBits x) := by
    have h3 : (2 : ℝ) ^ 194 + (Real.arcosh (val x) * 2 ^ 256 / 2 ^ 120 +
        Real.arcosh (val x) * 2 ^ 256 / 2 ^ 180) ≤ Real.arcosh (val x) * 2 ^ 256 := by
      have : (2 : ℝ) ^ 194 ≤ Real.arcosh (val x) * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by
        have := mul_le_mul_of_nonneg_right hY26 (by norm_num : (0 : ℝ) ≤ 2 ^ 256 - 2 ^ 136 - 2 ^ 76)
        refine le_trans ?_ this; norm_num
      linarith only [this]
    linarith only [h1', h3]
  exact_mod_cast h2

end Mathri.Asinh
