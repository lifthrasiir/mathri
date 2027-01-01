/-
`mathri_sinhf_in` with FMA, the strict enclosure of `sinh x` in every rounding mode: the kernels of
`mathri_sinhf_cr`, whose ends are cut from the word of their value (`Mathri.Sinh.F32.IN.Tab`), in front of the
ends of a tiny and a huge `x`, by selects (`Mathri.Sinh.F32.IN.Outer`), and of the CellPoly program of
`Mathri.Sinh.F32.IN.Inst`. The kernels need no axiom, the CellPoly program `Mathri.TMD.sinhf_cell`.
-/
module

public import Mathri.Promise.AnyModeIn
public import Mathri.Sinh.F32.CR.HypData
public import Mathri.Sinh.F32.IN.Inst
public import Mathri.Sinh.F32.IN.Outer
public import Mathri.Sinh.F32.IN.Tab
public import Mathri.Sinh.Promise

@[expose] public section

namespace Mathri.Sinh.F32.IN.GenSinh

open Mathri.Sinh

/-- What the kernels leave: the ends of a tiny and a huge `x`, else the CellPoly program. -/
def slow : Mathri.IR.Fn1I := sinhfOuterFn false Inst.S.cell "sinhf_in_rest" "mathri_sinhf_in"

/-- The program. -/
def fn : Mathri.IR.Fn1I := Tab.hypInFn Tab.SC false slow "sinhf_in_full" "mathri_sinhf_in"

theorem spec (m : Mathri.IR.Mode) : SinhSpec32In (fn.runM m) :=
  Tab.sinhInTab_spec Tab.SC_ok (sinhfOuterFn_spec false (Inst.S.cellSpec m) _ _) _ _

def certified : CertifiedSinhfIn where
  fn := fn
  theorem_ := "Mathri.Sinh.F32.IN.GenSinh.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_sinhf_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := sinhfIn
  onRun f := SinhSpec32In f
  promise_iff f := by
    show SinhSpec32In f.run ↔ SinhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Sinh.F32.IN.GenSinh.certified"
  anyMode := spec
  theorem_ := "Mathri.Sinh.F32.IN.GenSinh.spec"

end Mathri.Sinh.F32.IN.GenSinh
