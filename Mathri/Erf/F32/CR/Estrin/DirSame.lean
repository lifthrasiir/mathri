/-
The instance of `Mathri.Erf.dirFn` for `mathri_erff_cr`, and the check of an input that the axiom lists
(`dirSameOK`), in each of the modes other than round-to-nearest.
-/
module

public import Mathri.Erf.F32.CR.Estrin.DirFn

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1)

/-- The instance: 249 cells of width `1/32`, for `|x| < 31/8`. -/
abbrev erffD (T : List (BitVec 64)) : DirW := ⟨5, 124, 0x40780000, false, none, T⟩

/-- The check of an input in the mode `m`: in a cell, the result is that of `g`. -/
def dirSameOK (D : DirW) (g : Fn1) (w : ℕ) (m : Mode) : Bool :=
  !decide (dirIn D (ExecFloat.Binary.ofNatBits w)) ||
    decide (ExecFloat.Binary.toNatBits (rndM m (dirKer D m (ExecFloat.Binary.ofNatBits w))) =
      ExecFloat.Binary.toNatBits (g.runM m (ExecFloat.Binary.ofNatBits w)))

/-- An input that passes the check. -/
theorem dirSameOK_run {D : DirW} {g : Fn1} {x : Binary32} {m : Mode}
    (h : dirSameOK D g (ExecFloat.Binary.toNatBits x) m = true) (hi : dirIn D x) :
    rndM m (dirKer D m x) = g.runM m x := by
  unfold dirSameOK at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  simp only [hi, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndM m (dirKer D m x)), h,
    ExecFloat.Binary.ofNatBits_toNatBits]

end Mathri.Erf
