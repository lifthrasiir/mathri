/-
`mathri_log2p1f_p0`: faithful in every rounding mode with no axiom, with FMA (`certified`, `any`),
and its FMA-free variant under the same name (`noFma`, `noFma_any`), a program of its own: the same
shell and arms around the FMA-free `log2f_p0` kernel. Both call their kernel as a C function
(`log2p1f_p0_ker`, `log2p1f_p0n_ker`), with the tables and coefficients of `Mathri.Log2.F32.Inst`.
-/
module

public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.P0.NoFma
public import Mathri.Log2.F32.AnyMode.Fn
public import Mathri.Log2p1.F32.P0.Spec
public import Mathri.Log2p1.Promise
import Mathri.Log2.F32.AnyMode.Poly
import Mathri.Log2.F32.P0.NoFma.Poly

@[expose] public section

namespace Mathri.Log2p1.F32.P0.Gen

open Mathri.Log2p1 Mathri.Log2 Mathri.Log2.F32.Inst

/-- The faithful function with FMA, in every rounding mode. -/
def certified : CertifiedLog2p1f where
  fn := lpFnP0 "log2p1f_p0_ker" (l2KerIRG W (l2qTailIR q1 q2 q3)) "mathri_log2p1f_p0"
  p := 0
  theorem_ := "Mathri.Log2p1.F32.P0.Gen.certified"
  sound := log2p1Spec32_rn (by
    rw [lpFnP0_runM .nearest _ (l2qKerIR_evalM .nearest W q1 q2 q3)]
    exact lpFnP0_faithful .nearest (fun _ hx hpos => l2qKerM_spec .nearest inst.tab qinst hx hpos))

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : Log2p1Spec32 (certified.fn.runM m) 0 := by
  show Log2p1Spec32 ((lpFnP0 _ _ _).runM m) 0
  rw [lpFnP0_runM m _ (l2qKerIR_evalM m W q1 q2 q3)]
  exact lpFnP0_faithful m (fun _ hx hpos => l2qKerM_spec m inst.tab qinst hx hpos)

/-- The FMA-free variant, in every rounding mode. -/
def noFma : CertifiedLog2p1f where
  fn := lpFnP0 "log2p1f_p0n_ker" (l2KerIRG W (l2nTailIR q1 q2 q3)) "mathri_log2p1f_p0"
  p := 0
  theorem_ := "Mathri.Log2p1.F32.P0.Gen.noFma"
  sound := log2p1Spec32_rn (by
    rw [lpFnP0_runM .nearest _ (l2nKerIR_evalM .nearest W q1 q2 q3)]
    exact lpFnP0_faithful .nearest (fun _ hx hpos => l2nKerM_spec .nearest inst.tab qinst hx hpos))

/-- `noFma` is faithful in every rounding mode. -/
theorem noFma_any (m : Mathri.IR.Mode) : Log2p1Spec32 (noFma.fn.runM m) 0 := by
  show Log2p1Spec32 ((lpFnP0 _ _ _).runM m) 0
  rw [lpFnP0_runM m _ (l2nKerIR_evalM m W q1 q2 q3)]
  exact lpFnP0_faithful m (fun _ hx hpos => l2nKerM_spec m inst.tab qinst hx hpos)

end Mathri.Log2p1.F32.P0.Gen
