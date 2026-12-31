/-
`mathri_expf_p0_dir_scalar` uses the same kernel and cutoffs as the vector fallback.
The scalar edge path shares the narrowing operation between tiny inputs and both finite ends.
-/
module

public import Mathri.Exp.F32.P0.GenDir

@[expose] public section

namespace Mathri.Exp.F32.P0.GenDirScalar

open Mathri.IR

/-- The FMA-free fallback of the scalar programs. -/
def dirFn : Fn1 := GenDir.work true "mathri_expf_p0_dir_scalar"

theorem spec (m : Mode) : ExpSpec32 (dirFn.runM m) 0 :=
  GenDir.work_spec m _ _

def noFma : CertifiedExpf where
  fn := dirFn
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.GenDirScalar.noFma"
  sound := expSpec32_rn (spec .nearest)

theorem noFma_any (m : Mode) : ExpSpec32 (noFma.fn.runM m) 0 := spec m

end Mathri.Exp.F32.P0.GenDirScalar
