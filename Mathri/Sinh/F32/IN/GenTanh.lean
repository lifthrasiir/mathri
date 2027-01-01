/-
`mathri_tanhf_in` with FMA, the strict enclosure of `tanh x` in every rounding mode: in round-to-nearest-even
the kernels of `mathri_tanhf_cr` with the binary32 neighbour test (`Mathri.Sinh.F32.IN.Tab`), in front of
the earlier program (`Inst.tanhf_in`), and in the other modes the CellPoly program of
`Mathri.Sinh.F32.IN.Inst`, whose `tanhf_in` is the variant without FMA.
In both, the ends of a tiny and a huge `x` come first, by selects (`Mathri.Sinh.F32.IN.Outer`).
-/
module

public import Mathri.F32.DualIn
public import Mathri.Promise.AnyModeIn
public import Mathri.Sinh.F32.CR.TanhData
public import Mathri.Sinh.F32.IN.Inst
public import Mathri.Sinh.F32.IN.Outer
public import Mathri.Sinh.F32.IN.Tab
public import Mathri.Sinh.Promise

@[expose] public section

namespace Mathri.Sinh.F32.IN.GenTanh

open Mathri.Sinh

/-- The program in round-to-nearest-even. -/
def tab : Mathri.IR.Fn1I := Tanh.tanhInFn Tanh.TH (tanhfOuterFn false Inst.T.cell "tanhf_in_rest" "mathri_tanhf_in") "tanhf_in_full" "mathri_tanhf_in"

theorem tabSpec : TanhSpec32In tab.run :=
  Tanh.tanhInTab_spec (by decide +kernel) Tanh.TH_ok ((Mathri.IR.Fn1I.runM_nearest _) ▸ tanhfOuterFn_spec false (Inst.T.cellSpec .nearest) _ _) _ _

/-- The program in the other modes. -/
def dir : Mathri.IR.Fn1I := tanhfOuterFn true Inst.T.cell "tanhf_in_dir" "mathri_tanhf_in"

/-- The program. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_tanhf_in" tab dir

theorem spec (m : Mathri.IR.Mode) : TanhSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ tabSpec (fun m _ => tanhfOuterFn_spec true (Inst.T.cellSpec m) _ _) m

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
