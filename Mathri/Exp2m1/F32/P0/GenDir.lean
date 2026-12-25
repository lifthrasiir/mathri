/-
`mathri_exp2m1f_p0_dir`: `mathri_exp2m1f_cr` with `+∞` from `128` up in its overflow
branch (`Mathri.Exp2m1.dirFn`), faithful in every rounding mode on the axiom `Mathri.TMD.exp2m1f_cell`
(`Mathri.Exp2m1.e2m1DirTop_spec`). It uses no FMA. It serves no name of its own: the FMA-free
`mathri_exp2m1f_p0`, `_p3` and `_p14` run it outside round-to-nearest
(`Mathri.Registry.altModes32NoFma`), where `cr`'s own overflow (`MAX` in round-down and
round-toward-zero) is not the family's `+∞`.
-/
module

public import Mathri.Exp2m1.F32.P0.DirSpec
public import Mathri.Exp2m1.F32.CR.Gen
import Mathri.Exp2m1.F32.Shell

@[expose] public section

namespace Mathri.Exp2m1.F32.P0.GenDir

open Mathri.Exp2m1 Mathri.Exp2

/-- `cr` with the family's `+∞`. -/
def fn : Mathri.IR.Fn1 := dirFn CR.Gen.E CR.Gen.H "mathri_exp2m1f_p0_dir"

/-- `fn` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp2m1Spec32 (fn.runM m) 0 := by
  refine e2m1DirTop_spec CR.Gen.spec m (fun x hx h => ?_) (fun x h => ?_)
  · rw [fn, dirFn_runM m CR.Gen.hashOK]; exact shellF_big _ _ _ hx h
  · rw [fn, dirFn_runM m CR.Gen.hashOK, CR.Gen.fn, crFn_runM m CR.Gen.hashOK]
    exact shellF_congr_big _ _ _ fun hx => h hx

def certified : CertifiedExp2m1f where
  fn := fn
  p := 0
  theorem_ := "Mathri.Exp2m1.F32.P0.GenDir.certified"
  sound := by
    rw [show fn.run = fn.runM .nearest from (funext (Mathri.IR.Fn1.runM_nearest _)).symm]
    exact any .nearest

end Mathri.Exp2m1.F32.P0.GenDir
