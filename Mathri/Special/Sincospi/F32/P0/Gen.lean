/-
`mathri_sincospif_p0`: the binary32 `sin(πx)` and `cos(πx)` of one argument, each faithful, on every input,
with no axiom. With FMA one reduction for both, in every rounding mode without a guard
(`Mathri.Special.Sincospi.F32.AnyFn`, `any`); without, the table-free programs of `sinpif` and `cospif`.
-/
module

public import Mathri.Special.Sincospi.F32.AnyFn
public import Mathri.Special.Sincospi.F32.Fn
public import Mathri.Special.Sincospi.Promise
public import Mathri.Promise.AnyModeIn
public import Mathri.Pi.F32.P0.Inst
public import Mathri.Pi.F32.P0.WideInst

@[expose] public section

namespace Mathri.Special.Sincospi.F32.P0.Gen

open Mathri.Pi Mathri.Pi.F32 Mathri.Pi.F32.P0.WideInst

def p0Fn : IR.Fn1I := scAnyFn P0.Inst.sinpif_p0.fn P0.Inst.cospif_p0.fn "mathri_sincospif_p0"

/-- **`mathri_sincospif_p0` is faithful in every rounding mode.** -/
theorem p0_any (m : IR.Mode) : Spec32 (p0Fn.runM m) 0 :=
  scAnyFn_spec P0.Inst.sinpif_p0_any P0.Inst.cospif_p0_any _ m

def p0 : Certified32 where
  fn := p0Fn
  theorem_ := "Mathri.Special.Sincospi.F32.P0.Gen.p0"
  sound := p0Fn.runM_nearest ▸ p0_any .nearest

/-- It runs without the rounding-mode guard. -/
def any : AnyModeIn where
  F := sincospif
  onRun f := Spec32 f 0
  promise_iff f := by
    show Spec32 f.run 0 ↔ Spec32 (f.runM .nearest) 0
    rw [f.runM_nearest]
  fn := p0Fn
  implThm := "Mathri.Special.Sincospi.F32.P0.Gen.p0"
  anyMode := p0_any
  theorem_ := "Mathri.Special.Sincospi.F32.P0.Gen.p0_any"

def p0NoFma : Certified32 where
  fn := bothFn sinpif_p0NoFma.fn cospif_p0NoFma.fn "sinpif_p0_nf_wide" "cospif_p0_nf_wide" "mathri_sincospif_p0"
  theorem_ := "Mathri.Special.Sincospi.F32.P0.Gen.p0NoFma"
  sound := ⟨sinpif_p0NoFma.sound, cospif_p0NoFma.sound⟩

end Mathri.Special.Sincospi.F32.P0.Gen
