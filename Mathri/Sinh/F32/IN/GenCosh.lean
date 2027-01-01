/-
`mathri_coshf_in` with FMA, the strict enclosure of `cosh x` in every rounding mode: in round-to-nearest-even
the kernels of `mathri_coshf_cr` with the binary32 neighbour test (`Mathri.Sinh.F32.IN.Tab`), in front of
the earlier program (`InstRN.coshf_in`), and in the other modes the CellPoly program of
`Mathri.Sinh.F32.IN.Inst`, whose `coshf_in` is the variant without FMA.
In both, the ends of a tiny and a huge `x` come first, by selects (`Mathri.Sinh.F32.IN.Outer`).
-/
module

public import Mathri.F32.DualIn
public import Mathri.Promise.AnyModeIn
public import Mathri.Sinh.F32.CR.HypData
public import Mathri.Sinh.F32.IN.Inst
public import Mathri.Sinh.F32.IN.Outer
public import Mathri.Sinh.F32.IN.Tab
public import Mathri.Sinh.Promise

@[expose] public section

namespace Mathri.Sinh.F32.IN.GenCosh

open Mathri.Sinh

/-- The program in round-to-nearest-even. -/
def tab : Mathri.IR.Fn1I := Tab.hypInFn Tab.SC true (coshfOuterFn false InstRN.coshf_in.fn "coshf_in_rest" "mathri_coshf_in") "coshf_in_full" "mathri_coshf_in"

theorem tabSpec : CoshSpec32In tab.run :=
  Tab.coshInTab_spec Tab.SC_ok ((Mathri.IR.Fn1I.runM_nearest _) ▸ coshfOuterFn_spec false
    ((Mathri.IR.Fn1I.runM_nearest _).symm ▸ InstRN.coshf_in.sound) _ _) _ _

/-- The program in the other modes. -/
def dir : Mathri.IR.Fn1I := coshfOuterFn true Inst.C.cell "coshf_in_dir" "mathri_coshf_in"

/-- The program. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_coshf_in" tab dir

theorem spec (m : Mathri.IR.Mode) : CoshSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ tabSpec (fun m _ => coshfOuterFn_spec true (Inst.C.cellSpec m) _ _) m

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
