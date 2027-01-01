/-
`mathri_tanhf_in` with FMA, the strict enclosure of `tanh x` in every rounding mode: the kernels of
`mathri_tanhf_cr`, whose ends are cut from the word of their value (`Mathri.Sinh.F32.IN.Tab`), in front of the
ends of a tiny and a huge `x`, by selects (`Mathri.Sinh.F32.IN.Outer`), and of the CellPoly program of
`Mathri.Sinh.F32.IN.Inst`, which is the variant without FMA. The kernels need no axiom, the CellPoly program `Mathri.TMD.tanhf_cell`.
-/
module

public import Mathri.Promise.AnyModeIn
public import Mathri.Sinh.F32.CR.TanhData
public import Mathri.Sinh.F32.IN.Inst
public import Mathri.Sinh.F32.IN.Outer
public import Mathri.Sinh.F32.IN.Tab
public import Mathri.Sinh.Promise

@[expose] public section

namespace Mathri.Sinh.F32.IN.GenTanh

open Mathri.Sinh

/-- What the kernels leave: the ends of a tiny and a huge `x`, else the CellPoly program. -/
def slow : Mathri.IR.Fn1I := tanhfOuterFn false Inst.T.cell "tanhf_in_rest" "mathri_tanhf_in"

/-- The program. -/
def fn : Mathri.IR.Fn1I := Tanh.tanhInFn Tanh.TH slow "tanhf_in_full" "mathri_tanhf_in"

theorem spec (m : Mathri.IR.Mode) : TanhSpec32In (fn.runM m) :=
  Tanh.tanhInTab_spec (by decide +kernel) Tanh.TH_ok (tanhfOuterFn_spec false (Inst.T.cellSpec m) _ _) _ _

def certified : CertifiedTanhfIn where
  fn := fn
  theorem_ := "Mathri.Sinh.F32.IN.GenTanh.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_tanhf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := tanhfIn
  onRun f := TanhSpec32In f
  promise_iff f := by
    show TanhSpec32In f.run ↔ TanhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Sinh.F32.IN.GenTanh.certified"
  anyMode := spec
  theorem_ := "Mathri.Sinh.F32.IN.GenTanh.spec"

end Mathri.Sinh.F32.IN.GenTanh
