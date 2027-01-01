/-
`mathri_coshf_in` with FMA, the strict enclosure of `cosh x` in every rounding mode: the kernels of
`mathri_coshf_cr`, whose ends are cut from the word of their value (`Mathri.Sinh.F32.IN.Tab`), in front of the
ends of a tiny and a huge `x`, by selects (`Mathri.Sinh.F32.IN.Outer`), and of the CellPoly program of
`Mathri.Sinh.F32.IN.Inst`. The kernels need no axiom, the CellPoly program `Mathri.TMD.coshf_cell`.
-/
module

public import Mathri.Promise.AnyModeIn
public import Mathri.Sinh.F32.CR.HypData
public import Mathri.Sinh.F32.IN.Inst
public import Mathri.Sinh.F32.IN.Outer
public import Mathri.Sinh.F32.IN.Tab
public import Mathri.Sinh.Promise

@[expose] public section

namespace Mathri.Sinh.F32.IN.GenCosh

open Mathri.Sinh

/-- What the kernels leave: the ends of a tiny and a huge `x`, else the CellPoly program. -/
def slow : Mathri.IR.Fn1I := coshfOuterFn false Inst.C.cell "coshf_in_rest" "mathri_coshf_in"

/-- The program. -/
def fn : Mathri.IR.Fn1I := Tab.hypInFn Tab.SC true slow "coshf_in_full" "mathri_coshf_in"

theorem spec (m : Mathri.IR.Mode) : CoshSpec32In (fn.runM m) :=
  Tab.coshInTab_spec Tab.SC_ok (coshfOuterFn_spec false (Inst.C.cellSpec m) _ _) _ _

def certified : CertifiedCoshfIn where
  fn := fn
  theorem_ := "Mathri.Sinh.F32.IN.GenCosh.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_coshf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := coshfIn
  onRun f := CoshSpec32In f
  promise_iff f := by
    show CoshSpec32In f.run ↔ CoshSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Sinh.F32.IN.GenCosh.certified"
  anyMode := spec
  theorem_ := "Mathri.Sinh.F32.IN.GenCosh.spec"

end Mathri.Sinh.F32.IN.GenCosh
