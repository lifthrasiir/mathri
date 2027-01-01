/-
`mathri_sincosf_p0`: the binary32 `sin` and `cos` of one argument, each faithful, on every input, with no
axiom. With FMA it keeps that promise in every rounding mode (`any`), by another path in the directed modes; without, out
of the short path, it runs the programs that `mathri_sinf_p0` and `mathri_cosf_p0` run there.
-/
module

public import Mathri.Special.Sincos.F32.Fn
public import Mathri.Special.Sincos.F32.Any
public import Mathri.Special.Sincos.Promise
public import Mathri.Promise.AnyModeIn
public import Mathri.Sin.F32.P0.GenAny
public import Mathri.Cos.F32.P0.GenAny
public import Mathri.Sin.F32.NoFma
public import Mathri.Cos.F32.NoFma

@[expose] public section

namespace Mathri.Special.Sincos.F32.P0.Gen

open Mathri.Sin.Row Mathri.NoFma

def fn : IR.Fn1I := anyFn .fma Sin.F32.CR.Gen.W "mathri_sincosf_p0"

/-- **`mathri_sincosf_p0` with FMA is faithful in every rounding mode.** -/
theorem spec (m : IR.Mode) : Spec32 (fn.runM m) 0 :=
  anyFn_spec .fma Sin.F32.CR.Gen.W _
    (fun m => funext (Sin.anySinFnG_runM m .fma Sin.F32.CR.Gen.W _) ▸ Sin.F32.P0.GenAny.base_any m)
    (fun m => funext (Cos.anyCosFnG_runM m .fma Sin.F32.CR.Gen.W _) ▸ Cos.F32.P0.GenAny.base_any m) m

def p0 : Certified32 where
  fn := fn
  theorem_ := "Mathri.Special.Sincos.F32.P0.Gen.p0"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `p0` in every rounding mode. -/
def any : AnyModeIn where
  F := sincosf
  onRun f := Spec32 f 0
  promise_iff f := by
    show Spec32 f.run 0 ↔ Spec32 (f.runM .nearest) 0
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Special.Sincos.F32.P0.Gen.p0"
  anyMode := spec
  theorem_ := "Mathri.Special.Sincos.F32.P0.Gen.spec"

def p0NoFma : Certified32 where
  fn := sc32Fn true kcubNIR sinfP0.fn cosfP0.fn "sinf_p0_far" "cosf_p0_far" "mathri_sincosf_p0"
  theorem_ := "Mathri.Special.Sincos.F32.P0.Gen.p0NoFma"
  sound := by
    rw [funext (sc32Fn_run (fun p i r ρ => kcubNIR_eval p i r ρ) _ _ _ _ _ _)]
    exact sc32F_spec (rwRed_ok true) kcubN_ok sinfP0.sound cosfP0.sound

end Mathri.Special.Sincos.F32.P0.Gen
