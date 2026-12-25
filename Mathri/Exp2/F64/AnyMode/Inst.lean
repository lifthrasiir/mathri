/-
The binary64 `exp2` programs of every rounding mode (`Mathri.Exp2.anyFastFn`, `anynFastFn`) on the
512-entry table of `Mathri.Exp2.F64.AnyMode.Data`, and `mathri_exp2_p0` and `mathri_exp2_p1` (with
and without FMA) run as them outside round-to-nearest (`Mathri.AltMode64`,
`Mathri.Registry.altModes64`).
-/
module

public import Mathri.Exp2.F64.AnyMode.Data
public import Mathri.Exp2.F64.AnyMode.Kernel
public import Mathri.Exp2.F64.AnyMode.Spec
public import Mathri.Exp2.F64.PnInst
public import Mathri.Exp2.F64.P30.Gen
public import Mathri.Exp2.F64.P49.Gen
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Exp2.F64.AnyMode.Inst

open Mathri.Exp2 Mathri.F64 Mathri.Exp2.F64.Data FloatLib.Floats
open Mathri.IR (Mode Fn1D)

theorem inst : AnyInst W AnyMode.Data.T512 (6243314768165359 / 9007199254740992)
    (8655072057804175 / 36028797018963968) (124984141550211 / 2251799813685248)
    (5544473941134967 / 576460752303423488) where
  dec := F64.Inst.instP0.dec
  bnd := F64.Inst.instP0.bnd
  tab := AnyMode.Data.tab512OK
  poly := F64.Inst.instP0.poly

/-- The program with FMA of every mode, printed as `name`: each public name that runs it outside
round-to-nearest prints its own copy. -/
def any (name : String) : Fn1D := anyFastFn W AnyMode.Data.T512 name

/-- The program without FMA of every mode, printed as `name`. -/
def anyNoFma (name : String) : Fn1D := anynFastFn W AnyMode.Data.T512 name

theorem any_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hxa : |val x| < 1000) :
    Fin64 ((any name).runM m x) ∧
      |val ((any name).runM m x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x) := by
  unfold any; rw [anyFastFn_runM]; exact anyFast_spec inst hm hx hxa

theorem anyNoFma_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hxa : |val x| < 1000) :
    Fin64 ((anyNoFma name).runM m x) ∧
      |val ((anyNoFma name).runM m x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x) := by
  unfold anyNoFma; rw [anynFastFn_runM]; exact anynFast_spec inst hm hx hxa

/-- `mathri_exp2_p0`, `any` (as `mathri_exp2_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altExp2 F64.Inst.p0 le_rfl (any "mathri_exp2_p0_any") (any_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p0"

/-- `mathri_exp2_p1`, `any` (as `mathri_exp2_p1_any`) outside round-to-nearest. -/
def p1 : AltMode64 :=
  altExp2 F64.PnInst.p1 zero_le_one (any "mathri_exp2_p1_any") (any_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p1"

/-- `mathri_exp2_p0` without FMA, `anyNoFma` outside round-to-nearest. -/
def p0NoFma : AltMode64 :=
  altExp2 F64.Inst.p0NoFma le_rfl (anyNoFma "mathri_exp2_p0_any") (anyNoFma_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p0NoFma"

/-- `mathri_exp2_p1` without FMA, `anyNoFma` outside round-to-nearest. -/
def p1NoFma : AltMode64 :=
  altExp2 F64.Inst.p1NoFma zero_le_one (anyNoFma "mathri_exp2_p1_any") (anyNoFma_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p1NoFma"

/-- `mathri_exp2_p4`, `any` (as `mathri_exp2_p4_any`) outside round-to-nearest. -/
def p4 : AltMode64 :=
  altExp2 F64.PnInst.p4 (by decide) (any "mathri_exp2_p4_any") (any_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p4"

/-- `mathri_exp2_p4` without FMA, `anyNoFma` outside round-to-nearest. -/
def p4NoFma : AltMode64 :=
  altExp2 F64.PnInst.p4NoFma (by decide) (anyNoFma "mathri_exp2_p4_any") (anyNoFma_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p4NoFma"

/-- `mathri_exp2_p30`, `any` (as `mathri_exp2_p30_any`) outside round-to-nearest. -/
def p30 : AltMode64 :=
  altExp2 F64.P30.Gen.p30 (by decide) (any "mathri_exp2_p30_any") (any_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p30"

/-- `mathri_exp2_p49`, `any` (as `mathri_exp2_p49_any`) outside round-to-nearest. -/
def p49 : AltMode64 :=
  altExp2 F64.P49.Gen.p49 (by decide) (any "mathri_exp2_p49_any") (any_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p49"

/-- `mathri_exp2_p49` without FMA, `anyNoFma` outside round-to-nearest. -/
def p49NoFma : AltMode64 :=
  altExp2 F64.P49.Gen.p49NoFma (by decide) (anyNoFma "mathri_exp2_p49_any") (anyNoFma_spec _)
    "Mathri.Exp2.F64.AnyMode.Inst.p49NoFma"

end Mathri.Exp2.F64.AnyMode.Inst
