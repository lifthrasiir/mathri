/-
The accurate path of the binary64 `atan2_in` as a word program (`a2AccInWIR`: `cr`'s accurate path
with the truncating output `gA2OutZ`) keeps its promise `A2AccInSpec` (`a2AccIn_spec`): on the
tail's inputs, the ends of its word enclose the magnitude where the axiom leaves no binary64 near it.
-/
module

public import Mathri.Atan2.F64.IN.LinOut
public import Mathri.Atan2.F64.IN.Spec
import Mathri.F64.Scale
import Mathri.IR.LinInline

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (a64Pool)

/-- The accurate path of `atan2_in` as a word program on `[wa, wb, code]`. -/
def a2AccInWIR (D : A2AccData) : Exp [.u64, .u64, .u64] .u64 :=
  Lin.compile (fun _ e => e) _ (gA2XZ D 0).1 (gA2XZ D 0).2

/-- Its word: `a2AccIn` where the program's precondition holds. -/
private theorem a2AccInWIR_eval (pool : Nat → Binary32) {D : A2AccData} (hL : A2LinOK D = true)
    {wa wb : BitVec 64} {xpos inv : Bool} (hP : A2AccPre D wa.toNat wb.toNat xpos inv) :
    a2WordF pool (a2AccInWIR D) wa wb (BitVec.ofNat 64 (a2Code xpos inv)) =
      BitVec.ofNat 64 (a2AccIn D wa.toNat wb.toNat xpos inv) := by
  unfold a2WordF a2AccInWIR
  refine Lin.compile_spec pool _ (fun _ e => e) _ _
    (· = BitVec.ofNat 64 (a2AccIn D wa.toNat wb.toNat xpos inv)) fun _ _ e he => ?_
  rw [he]
  exact gA2XZ_run _ hL (word_cons_zero _ _) (by rw [word_cons_succ, word_cons_zero])
    (by rw [word_cons_succ, word_cons_succ, word_cons_zero]) hP

/-- **The accurate path of `atan2_in` keeps its promise.** -/
theorem a2AccIn_spec {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true) :
    A2AccInSpec (a2AccM (a2WordF a64Pool (a2AccInWIR D))) := by
  intro A B xpos inv fA fB hB1 _ hAB hq hax
  have hB : 0 < val B := lt_of_lt_of_le (by norm_num) hB1
  have hA : 0 < val A := by
    have : 0 < val A / val B := lt_of_lt_of_le (by positivity) hq
    exact (div_pos_iff_of_pos_right hB).1 this
  have hq57 : 1 / 2 ^ 57 ≤ val A / val B := le_trans (by norm_num) hq
  obtain ⟨hP, -, -, -⟩ := a2Acc_core hI fA fB hA hAB hB1 hq57 xpos inv
  rw [← sp64_bits A, ← sp64_bits B] at hP
  have hw := a2AccInWIR_eval a64Pool hL hP
  rw [sp64_bits, sp64_bits] at hw
  obtain ⟨hlt, -, hE⟩ := a2AccIn_encl hI fA fB hA hAB hB1 hq57 xpos inv hax
  unfold a2AccM
  rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, toNatBits_ofNatBits_lt _ hlt]
  exact hE

end Mathri.Atan2
