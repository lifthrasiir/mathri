/-
`mathri_sinhf_in` with FMA, the strict enclosure of `sinh x` in every rounding mode: in round-to-nearest-even
the kernels of `mathri_sinhf_cr` with the binary32 neighbour test (`Mathri.Sinh.F32.IN.Tab`), in front of
the earlier program (`InstRN.sinhf_in`), and in the other modes the CellPoly program of
`Mathri.Sinh.F32.IN.Inst`, whose `sinhf_in` is the variant without FMA.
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

namespace Mathri.Sinh.F32.IN.GenSinh

open Mathri.Sinh

/-- The program in round-to-nearest-even. -/
def tab : Mathri.IR.Fn1I := Tab.hypInFn Tab.SC false (sinhfOuterFn false InstRN.sinhf_in.fn "sinhf_in_rest" "mathri_sinhf_in") "sinhf_in_full" "mathri_sinhf_in"

theorem tabSpec : SinhSpec32In tab.run :=
  Tab.sinhInTab_spec Tab.SC_ok ((Mathri.IR.Fn1I.runM_nearest _) ▸ sinhfOuterFn_spec false
    ((Mathri.IR.Fn1I.runM_nearest _).symm ▸ InstRN.sinhf_in.sound) _ _) _ _

/-- The program in the other modes. -/
def dir : Mathri.IR.Fn1I := sinhfOuterFn true Inst.S.cell "sinhf_in_dir" "mathri_sinhf_in"

/-- The program. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_sinhf_in" tab dir

theorem spec (m : Mathri.IR.Mode) : SinhSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ tabSpec (fun m _ => sinhfOuterFn_spec true (Inst.S.cellSpec m) _ _) m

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
