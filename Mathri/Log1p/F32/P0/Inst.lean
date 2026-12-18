/-
`mathri_log1pf_p0`: faithful in every rounding mode with no axiom, with FMA (`log1pf_p0`,
`log1pf_p0_any`) and without FMA (`log1pf_p0NoFma`, `log1pf_p0NoFma_any`), sharing the
128-entry base-`e` tables `IT`, `LH` and `wL2H` of `Mathri.Asinh.F32.CR.CellPoly.Inst.atanhfW`
and the last rounding `Mathri.F32.rndBIR` (`Mathri.Log1p.F32.P0.Spec`).
-/
module

public import Mathri.Log1p.F32.P0.Spec
public import Mathri.Asinh.F32.CR.CellPoly.Inst

@[expose] public section

namespace Mathri.Log1p.F32.P0.Inst

open Mathri.Log1p Mathri.Asinh
open Mathri.Asinh.F32.CR.CellPoly.Inst (atanhfW atanhf_words)

def log1pf_p0 : CertifiedLog1pf where
  fn := log1pfP0FnFma atanhfW "mathri_log1pf_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F32.P0.Inst.log1pf_p0"
  sound := fn1_rn (S := fun f => Log1pSpec32 f 0)
    (log1pfP0FnFma_faithful (cpWordsOK_spec atanhf_words) _ .nearest)

/-- `log1pf_p0` is faithful in every rounding mode. -/
theorem log1pf_p0_any (m : Mathri.IR.Mode) : Log1pSpec32 (log1pf_p0.fn.runM m) 0 :=
  log1pfP0FnFma_faithful (cpWordsOK_spec atanhf_words) _ m

def log1pf_p0NoFma : CertifiedLog1pf where
  fn := log1pfP0FnNf atanhfW "mathri_log1pf_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F32.P0.Inst.log1pf_p0NoFma"
  sound := fn1_rn (S := fun f => Log1pSpec32 f 0)
    (log1pfP0FnNf_faithful (cpWordsOK_spec atanhf_words) _ .nearest)

/-- `log1pf_p0NoFma` is faithful in every rounding mode. -/
theorem log1pf_p0NoFma_any (m : Mathri.IR.Mode) : Log1pSpec32 (log1pf_p0NoFma.fn.runM m) 0 :=
  log1pfP0FnNf_faithful (cpWordsOK_spec atanhf_words) _ m

end Mathri.Log1p.F32.P0.Inst
