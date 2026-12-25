/-
`mathri_exp10m1f_p0_dir`: `mathri_exp10m1f_cr` with `+∞` from `0x1.344136p5` up in its overflow
branch (`Mathri.Exp10m1.x1DirFn`), faithful in every rounding mode on the axiom
`Mathri.TMD.exp10m1f_cell` (`Mathri.Exp10m1.x1DirTop_spec`). It uses no FMA. It serves no name of its own: the FMA-free
`mathri_exp10m1f_p0`, `_p4` and `_p14` run it outside round-to-nearest
(`Mathri.Registry.altModes32NoFma`), where `cr`'s own overflow (`MAX` in round-down and
round-toward-zero) is not the family's `+∞`.
-/
module

public import Mathri.Exp10m1.F32.P0.DirSpec
public import Mathri.Exp10m1.F32.CR.Gen
import Mathri.Exp10m1.F32.CR.Shell

@[expose] public section

namespace Mathri.Exp10m1.F32.P0.GenDir

open Mathri.Exp10m1 Mathri.Exp2

/-- `cr` with the family's `+∞`. -/
def fn : Mathri.IR.Fn1 := x1DirFn Data.W CR.Gen.X CR.Gen.H "mathri_exp10m1f_p0_dir"

/-- `fn` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Exp10m1Spec32 (fn.runM m) 0 := by
  refine x1DirTop_spec CR.Gen.spec m (fun x hx h => ?_) (fun x h => ?_)
  · rw [fn, x1DirFn_runM m Data.W CR.Gen.hashOK]; exact x1Dir_big hx h
  · rw [fn, x1DirFn_runM m Data.W CR.Gen.hashOK, CR.Gen.fn, x1CRFn_runM m Data.W CR.Gen.hashOK]
    exact x1Dir_rest h

def certified : CertifiedExp10m1f where
  fn := fn
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.GenDir.certified"
  sound := by
    rw [show fn.run = fn.runM .nearest from (funext (Mathri.IR.Fn1.runM_nearest _)).symm]
    exact any .nearest

end Mathri.Exp10m1.F32.P0.GenDir
