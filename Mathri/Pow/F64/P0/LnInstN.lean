/-
`mathri_pown_p0` with FMA on the natural-logarithm fast path of `pow_p0`
(`Mathri.Pow.F64.Ln.pfnFastIR`), around the core `pown_ln_core` (`Mathri.Pow.F64.Ln.pfnMagW`), which
calls `pown_core` off its fast path. Within an ulp, with no axiom.
-/
module

public import Mathri.Pow.F64.P0.LnWrapN
public import Mathri.Pow.F64.P0.LnOrd
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Pow.F64.P0.LnInstN

open Mathri.Pow Mathri.IR
open Mathri.Pow.F64.Ln (pfnFastIR pfnCallIR pfnFast_run pown_p0f pfOrdOK)

/-- `mathri_pown_p0` with FMA. -/
def pown_p0 : CertifiedPown where
  fn := ⟨"mathri_pown_p0", pfnFastIR Log2.F64.Data.W Exp2.F64.P0.Data.T256 "pown_p0_slow"
    (pownIR (pfnCallIR "pown_ln_core" "pown_core" Log2.F64.Data.W Exp2.F64.Data.W
      Exp2.F64.P0.Data.T256))⟩
  p := 0
  theorem_ := "Mathri.Pow.F64.P0.LnInstN.pown_p0"
  sound := by
    rw [pfnFast_run]
    exact pown_p0f Log2.F64.Inst.inst pfOrdOK Exp2.F64.Inst.inst Exp2.F64.Inst.instP0
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by decide +kernel) _

end Mathri.Pow.F64.P0.LnInstN
