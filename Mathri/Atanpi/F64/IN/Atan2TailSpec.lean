/-
The tail of the binary64 `atan2pi_in` (`a2pTail64In`) encloses its target `a2G xpos inv (arctan Q)/π`
strictly, on `A ≤ B`, `1/2 ≤ B < 1`, `Q = A/B ≥ 2^-55`, where no binary64 lies within `2^-224` of
the target, relatively (`a2pTail64In_enclX`): the fast pair times `1/π` meets `ZivIn62`
(`mulZ_ziv`), so the selection encloses (`ap_in_sel61`), and so does the accurate path's
truncation (`a2pAccIn_encl` through `a2pAccInWIR_eval`).
-/
module

public import Mathri.Atanpi.F64.IN.Atan2Fn
public import Mathri.Atan.F64.CR.AccInst
public import Mathri.F64.EndsX
import Mathri.Atanpi.F64.IN.Atan2Ends
import Mathri.Atanpi.F64.CR.Atan2TailSpec
import Mathri.Atan2.F64.CR.Fast

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64CRWords A64K2OK a64Pool arc64InSel)
open Mathri.Atan2 (A2AccData A2AccInst A2LinOK a2Code a2WordF a2AccM a2G)

set_option exponentiation.threshold 2000

section
variable {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hI hL

/-- **The accurate path's truncation encloses the target**, where no binary64 lies within
`2^-224` of it. -/
theorem a2pAccInM_encl {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B)
    (hAB : val A ≤ val B) (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool)
    (hax : ∀ z : Binary64, Fin64 z →
      |a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| / 2 ^ 224 <
        |val z - a2G xpos inv (Real.arctan (val A / val B)) / Real.pi|) :
    Encl (endsSF (a2AccM (a2WordF a64Pool (a2pAccInWIR D)) A B xpos inv)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
          (a2AccM (a2WordF a64Pool (a2pAccInWIR D)) A B xpos inv)))).1
      (endsSF (a2AccM (a2WordF a64Pool (a2pAccInWIR D)) A B xpos inv)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
          (a2AccM (a2WordF a64Pool (a2pAccInWIR D)) A B xpos inv)))).2
      (a2G xpos inv (Real.arctan (val A / val B)) / Real.pi) := by
  have hB : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  have hA : 0 < val A := by
    have : 0 < val A / val B := lt_of_lt_of_le (by positivity) hq
    exact (div_pos_iff_of_pos_right hB).1 this
  have hq57 : 1 / 2 ^ 57 ≤ val A / val B := le_trans (by norm_num) hq
  obtain ⟨hP, -, -, -⟩ := Mathri.Atan2.a2Acc_core hI fA fB hA hAB hB1 hq57 xpos inv
  rw [← sp64_bits A, ← sp64_bits B] at hP
  have hw := a2pAccInWIR_eval a64Pool hL hP
  rw [sp64_bits, sp64_bits] at hw
  obtain ⟨hlt, fw, he⟩ := a2pAccIn_encl hI fA fB hA hAB hB1 hq57 xpos inv hax
  unfold a2AccM
  rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, toNatBits_ofNatBits_lt _ hlt]
  exact he

/-- **The tail encloses strictly**, given the axiom's gap. -/
theorem a2pTail64In_enclX {W : A64CRWords} (hK : A64K2OK W) {A B : Binary64} (fA : Fin64 A)
    (fB : Fin64 B) (hB1 : 1 / 2 ≤ val B) (hB2 : val B < 1) (hAB : val A ≤ val B)
    (hq : 1 / 2 ^ 55 ≤ val A / val B) (xpos inv : Bool)
    (hax : ∀ z : Binary64, Fin64 z →
      |a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| / 2 ^ 224 <
        |val z - a2G xpos inv (Real.arctan (val A / val B)) / Real.pi|) :
    EnclX (a2pTail64In fm W (a2AccM (a2WordF a64Pool (a2pAccInWIR D))) A B xpos inv).1
      (a2pTail64In fm W (a2AccM (a2WordF a64Pool (a2pAccInWIR D))) A B xpos inv).2
      (a2G xpos inv (Real.arctan (val A / val B)) / Real.pi) := by
  have hB0 : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  obtain ⟨hT0, hT1⟩ := a2pT_bounds hq ((div_le_one hB0).2 hAB) xpos inv
  have hz := mulZ_ziv fm (Mathri.Atan2.a2Fast_zin (fm := fm) hK fA fB hB1 hB2 hAB hq xpos inv) hT0 hT1
  rw [mul_one_div] at hz
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_d2
  have hY0 : 1 / 2 ^ 61 ≤ a2G xpos inv (Real.arctan (val A / val B)) / Real.pi := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 1 / 2 ^ 61 * Real.pi ≤ 1 / 2 ^ 61 * 3.15 :=
      mul_le_mul_of_nonneg_left hp4.le (by positivity)
    have h2 : (1 / 2 ^ 61 * 3.15 : ℝ) ≤ 1 / 2 ^ 59 := by norm_num
    linarith only [hT0, h1, h2]
  have hY1 : a2G xpos inv (Real.arctan (val A / val B)) / Real.pi ≤ 1100 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hT1, hp3]
  have hYa : |a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| =
      a2G xpos inv (Real.arctan (val A / val B)) / Real.pi :=
    abs_of_pos (lt_of_lt_of_le (by norm_num) hY0)
  have hE := ap_in_sel61 hz (by rw [hYa]; exact hY0) (by rw [hYa]; exact hY1)
    (a2pAccInM_encl hI hL fA fB hB1 hAB hq xpos inv hax)
  unfold a2pTail64In
  refine enclX_of_ne hE (fun z fz e => ?_) ?_
  · have h := hax z fz
    rw [e, sub_self, abs_zero] at h
    have : 0 ≤ |a2G xpos inv (Real.arctan (val A / val B)) / Real.pi| / 2 ^ 224 := by positivity
    linarith only [h, this]
  · rw [hYa]
    exact le_trans (by norm_num) hY0

end

end Mathri.Atanpi
