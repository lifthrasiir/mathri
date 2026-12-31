/-
The tail of the correctly rounded binary64 `atan2pi` (`a2pTail64CR` around the accurate path's word
program `a2pAccWIR`), on `A ≤ B`, `1/2 ≤ B < 1`, `A/B ≥ 2^-55`:

* `a2pTail64CR_rn`, with no axiom: where it does not fail, it is `RN(a2G xpos inv (arctan (A/B))/π)`:
  the fast pair times `1/π` is within `40·2^-69` of the target (`mulZ_ziv` on `a2Fast_zin`), so
  Ziv's test passing decides the rounding (`zivPi`); otherwise the accurate path's word is not `0`
  and is that rounding (`a2pAcc_exact`).
* `a2pTail64CR_nf`: it does not fail where everything within `2^-224` of the target, relatively,
  rounds alike (`a2pAcc_ne`).
-/
module

public import Mathri.Atanpi.F64.CR.Atan2Fn
public import Mathri.Atan.F64.CR.AccInst
import Mathri.Atan2.F64.CR.Fast
import Mathri.Atanpi.F64.Ziv
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64CRWords A64K2OK a64Pool)
open Mathri.Atan2 (A2AccData A2AccInst A2LinOK a2Code a2WordF a2AccM a2G a2Out a2K)

set_option exponentiation.threshold 2000

/-- `N₂ < 2^256` for `N < 2^256`. -/
theorem a2pN2_lt {N : ℕ} (h : N < 2 ^ 256) : a2pN2 N < 2 ^ 256 := by
  unfold a2pN2
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  exact Nat.mul_lt_mul'' h a2pIP_lt

/-- `atan2`'s output word is below `2^64`. -/
theorem a2Out_lt64 {N e : ℕ} (h2 : N < 2 ^ 256) : a2Out N e < 2 ^ 64 := by
  unfold a2Out a2K
  dsimp only
  split_ifs <;> simp only [Nat.reducePow, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] <;> omega

/-- The target of the tail: `2^-59 ≤ a2G xpos inv (arctan Q) ≤ 7/2` for `2^-55 ≤ Q ≤ 1`. -/
theorem a2pT_bounds {Q : ℝ} (hq : 1 / 2 ^ 55 ≤ Q) (hQ1 : Q ≤ 1) (xpos inv : Bool) :
    1 / 2 ^ 59 ≤ a2G xpos inv (Real.arctan Q) ∧ a2G xpos inv (Real.arctan Q) ≤ 7 / 2 := by
  have hQ0 : 0 ≤ Q := le_trans (by norm_num) hq
  have hl := Mathri.Real.div_one_add_sq_le_arctan hQ0
  have ht1 := Mathri.Real.arctan_le_pi_div_four hQ1
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_d2
  have hlo : 1 / 2 ^ 56 ≤ Real.arctan Q := by
    refine le_trans ?_ hl
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hq, hQ1, hQ0]
  have ht0 : (0 : ℝ) ≤ Real.arctan Q := le_trans (by norm_num) hlo
  cases xpos <;> cases inv <;> simp only [a2G, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith only [hlo, ht0, ht1, hp3, hp4]

section
variable {W : A64CRWords} (hK : A64K2OK W) {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hI hL

/-- The word the tail's accurate path gives. -/
theorem a2pTail_word {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B)
    (hAB : val A ≤ val B) (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool) :
    (a2WordF a64Pool (a2pAccWIR D) (bits64 A) (bits64 B) (BitVec.ofNat 64 (a2Code xpos inv))).toNat =
      a2pAcc D (ExecFloat.Binary.toNatBits A) (ExecFloat.Binary.toNatBits B) xpos inv ∧
    0 < val A ∧ 1 / 2 ^ 57 ≤ val A / val B := by
  have hB : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  have hA : 0 < val A := by
    have : 0 < val A / val B := lt_of_lt_of_le (by positivity) hq
    exact (div_pos_iff_of_pos_right hB).1 this
  have hq57 : 1 / 2 ^ 57 ≤ val A / val B := le_trans (by norm_num) hq
  obtain ⟨hP, -, -, -⟩ := Mathri.Atan2.a2Acc_core hI fA fB hA hAB hB1 hq57 xpos inv
  have hN := hP.2.2
  rw [← sp64_bits A, ← sp64_bits B] at hP
  have hw := a2pAccWIR_eval a64Pool hL hP
  rw [sp64_bits, sp64_bits] at hw
  refine ⟨?_, hA, hq57⟩
  rw [hw, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (a2Out_lt64 (a2pN2_lt hN))

include hK in
/-- **The tail is correctly rounded** when it does not fail. -/
theorem a2pTail64CR_rn {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B)
    (hB2 : val B < 1) (hAB : val A ≤ val B) (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool)
    (hf : a2pTailFails fm W (a2WordF a64Pool (a2pAccWIR D)) A B xpos inv = false) :
    Fin64 (a2pTail64CR fm W (a2AccM (a2WordF a64Pool (a2pAccWIR D))) A B xpos inv) ∧
      val (a2pTail64CR fm W (a2AccM (a2WordF a64Pool (a2pAccWIR D))) A B xpos inv) =
        Model.roundAt fmt (a2G xpos inv (Real.arctan (val A / val B)) / Real.pi) := by
  have hz := Mathri.Atan2.a2Fast_zin (fm := fm) hK fA fB hB1 hB2 hAB hq xpos inv
  have hB : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  have hQ1 : val A / val B ≤ 1 := by rw [div_le_one hB]; exact hAB
  obtain ⟨hT0, hT1⟩ := a2pT_bounds hq hQ1 xpos inv
  have hz62 := mulZ_ziv fm hz hT0 hT1
  rw [mul_one_div] at hz62
  obtain ⟨hw, hA, hq57⟩ := a2pTail_word hI hL fA fB hB1 hAB hq xpos inv
  unfold a2pTail64CR
  unfold a2pTailFails at hf
  by_cases h : 0 < (bits64 (ap64Ziv (a2pFastZ fm W A B xpos inv)).1 ^^^
      bits64 (ap64Ziv (a2pFastZ fm W A B xpos inv)).2).toNat
  · rw [ite_eq_left h]
    rw [decide_eq_true h, Bool.true_and, decide_eq_false_iff_not, hw] at hf
    show Fin64 (d64 _) ∧ val (d64 _) = _
    rw [hw]
    exact a2pAcc_exact hI fA fB hA hAB hB1 hq57 xpos inv hf
  · rw [ite_eq_right h]
    have heq := Mathri.Atan.fk_xor_eq h
    obtain ⟨fh, fl, hy, hl, hlow, hy1⟩ := hz62
    obtain ⟨fE, vE⟩ := fk_EZ
    exact zivPi fh fl fE vE hy hl hlow hy1 (congrArg val heq)

/-- **The tail does not fail** where everything within `2^-224` of its target rounds alike. -/
theorem a2pTail64CR_nf {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B)
    (hAB : val A ≤ val B) (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool)
    (hT : Model.roundAt fmt (a2G xpos inv (Real.arctan (val A / val B)) / Real.pi -
        |a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| / 2 ^ 224) =
      Model.roundAt fmt (a2G xpos inv (Real.arctan (val A / val B)) / Real.pi +
        |a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| / 2 ^ 224)) :
    a2pTailFails fm W (a2WordF a64Pool (a2pAccWIR D)) A B xpos inv = false := by
  obtain ⟨hw, hA, hq57⟩ := a2pTail_word hI hL fA fB hB1 hAB hq xpos inv
  unfold a2pTailFails
  rw [hw, decide_eq_false (a2pAcc_ne hI fA fB hA hAB hB1 hq57 xpos inv hT), Bool.and_false]

end

end Mathri.Atanpi
