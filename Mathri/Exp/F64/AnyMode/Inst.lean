/-
The binary64 `exp` programs of every rounding mode (`Mathri.Exp.expAnyFn`, `expnAnyFn`) on the
512-entry table of `Mathri.Exp2.F64.AnyMode.Data`, and `mathri_exp_p0`, `mathri_exp_p1` and
`mathri_exp_p9` (with FMA; the first two without as well) run as them outside round-to-nearest
(`Mathri.AltMode64`, `Mathri.Registry.altModes64`).
-/
module

public import Mathri.Exp.F64.AnyMode.Kernel
public import Mathri.Exp.F64.AnyMode.Spec
public import Mathri.Exp.F64.PnInst
public import Mathri.Exp.F64.P30.Gen
public import Mathri.Exp.F64.P49.Gen
public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.P9.Gen
public import Mathri.Exp2.F64.AnyMode.Data

@[expose] public section

namespace Mathri.Exp.F64.AnyMode.Inst

open Mathri.Exp Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)

/-- The program with FMA of every mode, printed as `name`: each public name that runs it outside
round-to-nearest prints its own copy. -/
def any (name : String) : Fn1D := expAnyFn Exp2.F64.AnyMode.Data.T512 name

/-- The program without FMA of every mode, printed as `name`. -/
def anyNoFma (name : String) : Fn1D := expnAnyFn Exp2.F64.AnyMode.Data.T512 name

theorem any_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 ((any name).runM m x) ∧
      |val ((any name).runM m x) - Real.exp (val x)| ≤ ulp (Real.exp (val x)) := by
  unfold any; rw [expAnyFn_runM]; exact expAny_spec Exp2.F64.AnyMode.Data.tab512OK hm hx hxa

theorem anyNoFma_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 ((anyNoFma name).runM m x) ∧
      |val ((anyNoFma name).runM m x) - Real.exp (val x)| ≤ ulp (Real.exp (val x)) := by
  unfold anyNoFma; rw [expnAnyFn_runM]; exact expnAny_spec Exp2.F64.AnyMode.Data.tab512OK hm hx hxa

/-- `mathri_exp_p0`, `any` (as `mathri_exp_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altExp F64.PnInst.p0 le_rfl (any "mathri_exp_p0_any") (any_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p0"

/-- `mathri_exp_p1`, `any` (as `mathri_exp_p1_any`) outside round-to-nearest. -/
def p1 : AltMode64 :=
  altExp F64.PnInst.p1 zero_le_one (any "mathri_exp_p1_any") (any_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p1"

/-- `mathri_exp_p9`, `any` (as `mathri_exp_p9_any`) outside round-to-nearest. -/
def p9 : AltMode64 :=
  altExp F64.P9.Gen.certified (by decide) (any "mathri_exp_p9_any") (any_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p9"

/-- `mathri_exp_p0` without FMA, `anyNoFma` outside round-to-nearest. -/
def p0NoFma : AltMode64 :=
  altExp F64.PnInst.p0NoFma le_rfl (anyNoFma "mathri_exp_p0_any") (anyNoFma_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p0NoFma"

/-- `mathri_exp_p1` without FMA, `anyNoFma` outside round-to-nearest. -/
def p1NoFma : AltMode64 :=
  altExp F64.Inst.p1NoFma zero_le_one (anyNoFma "mathri_exp_p1_any") (anyNoFma_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p1NoFma"

/-- `mathri_exp_p4`, `any` (as `mathri_exp_p4_any`) outside round-to-nearest. -/
def p4 : AltMode64 :=
  altExp F64.PnInst.p4 (by decide) (any "mathri_exp_p4_any") (any_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p4"

/-- `mathri_exp_p4` without FMA, `anyNoFma` outside round-to-nearest. -/
def p4NoFma : AltMode64 :=
  altExp F64.PnInst.p4NoFma (by decide) (anyNoFma "mathri_exp_p4_any") (anyNoFma_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p4NoFma"

/-- `mathri_exp_p30`, `any` (as `mathri_exp_p30_any`) outside round-to-nearest. -/
def p30 : AltMode64 :=
  altExp F64.P30.Gen.p30 (by decide) (any "mathri_exp_p30_any") (any_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p30"

/-- `mathri_exp_p30` without FMA, `anyNoFma` outside round-to-nearest. -/
def p30NoFma : AltMode64 :=
  altExp F64.P30.Gen.p30NoFma (by decide) (anyNoFma "mathri_exp_p30_any") (anyNoFma_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p30NoFma"

/-- `mathri_exp_p49`, `any` (as `mathri_exp_p49_any`) outside round-to-nearest. -/
def p49 : AltMode64 :=
  altExp F64.P49.Gen.p49 (by decide) (any "mathri_exp_p49_any") (any_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p49"

/-- `mathri_exp_p49` without FMA, `anyNoFma` outside round-to-nearest. -/
def p49NoFma : AltMode64 :=
  altExp F64.P49.Gen.p49NoFma (by decide) (anyNoFma "mathri_exp_p49_any") (anyNoFma_spec _)
    "Mathri.Exp.F64.AnyMode.Inst.p49NoFma"

end Mathri.Exp.F64.AnyMode.Inst
