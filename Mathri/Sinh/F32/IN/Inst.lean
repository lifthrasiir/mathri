/-
`mathri_sinhf_in`, `mathri_coshf_in` and `mathri_tanhf_in`, the strict enclosures of `sinh x`,
`cosh x` and `tanh x` in every rounding mode under the axioms of `mathri_<f>f_cr`
(`Mathri.TMD.sinhf_cell`, `coshf_cell`, `tanhf_cell`; `Mathri.Sinh.hcpInSinhFn_spec` and the
like). `sinhf_in` and `coshf_in` run the earlier programs of `Mathri.Sinh.F32.IN.InstRN` in
round-to-nearest-even, where they are faster, and the CellPoly programs in the other modes
(`Mathri.F32.dualInFn`); `tanhf_in` runs its CellPoly program in every mode
(the scalar code with FMA: `GenTanh`). The ends of a tiny and a huge `x` come by selects
(`Mathri.Sinh.F32.IN.Outer`). The CellPoly programs
are the kernels of `mathri_<f>f_cr` (`Mathri.Sinh.F32.CR.CellPoly.Gen<F>`) inside the interval
shells of `Mathri.Sinh.F32.IN.CellFn`, with the exceptions of `_cr` and, for `cosh`, the evaluated
inputs of `_cr` whose kernel result lies outside the cell (its binary64 rounds alike in every mode)
listed with the binary64 that `_cr` checks in the cell. The C runs them without the rounding-mode
guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Sinh.F32.IN.CellSpec
public import Mathri.Sinh.F32.IN.InstRN
public import Mathri.Sinh.F32.IN.Outer
public import Mathri.F32.DualIn
public import Mathri.Sinh.F32.CR.CellPoly.GenSinh
public import Mathri.Sinh.F32.CR.CellPoly.GenCosh
public import Mathri.Sinh.F32.CR.CellPoly.GenTanh
public import Mathri.Promise.AnyModeIn
public import Mathri.Sinh.Promise

@[expose] public section

namespace Mathri.Sinh.F32.IN.Inst

open Mathri.Sinh Mathri.CellPoly

set_option maxRecDepth 100000

/-! ## `sinhf_in` -/

namespace S
open Mathri.Sinh.F32.CR.CellPoly.GenSinh

theorem exc : hcpExcOK .sinh E Mathri.TMD.sinhfCellNear = true := excOK
theorem cov : hcpCover Mathri.TMD.sinhfCellNear
    ((ev0 ++ ev1 ++ ev2 ++ ev3).map Prod.fst ++ E.map Prod.fst) = true := cover
theorem same : hcpEvSame E (ev0 ++ ev1 ++ ev2 ++ ev3) = true := by decide +kernel

/-- The CellPoly program. -/
def cell : Mathri.IR.Fn1I := hcpInFn W .sinh E H "mathri_sinhf_in"

theorem cellSpec (m : Mathri.IR.Mode) : SinhSpec32In (cell.runM m) :=
  hcpInSinhFn_spec ok Mathri.TMD.sinhf_cell exc cov same hashOK _ m

/-- The earlier program in round-to-nearest-even, the CellPoly program in the other modes. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_sinhf_in"
  (sinhfOuterFn true InstRN.sinhf_in.fn "sinhf_in_nf_rest" "mathri_sinhf_in") (sinhfOuterFn true cell "sinhf_in_nf_dir" "mathri_sinhf_in")

theorem spec (m : Mathri.IR.Mode) : SinhSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ ((Mathri.IR.Fn1I.runM_nearest _) ▸ sinhfOuterFn_spec true
    ((Mathri.IR.Fn1I.runM_nearest _).symm ▸ InstRN.sinhf_in.sound) _ _)
    (fun m _ => sinhfOuterFn_spec true (cellSpec m) _ _) m

end S

/-- The enclosure of `sinh x`. -/
def sinhf_in : CertifiedSinhfIn where
  fn := S.fn
  theorem_ := "Mathri.Sinh.F32.IN.Inst.sinhf_in"
  sound := S.fn.runM_nearest ▸ S.spec .nearest

/-- `mathri_sinhf_in` in every rounding mode. -/
def sinhAny : AnyModeIn where
  F := sinhfIn
  onRun f := SinhSpec32In f
  promise_iff f := by
    show SinhSpec32In f.run ↔ SinhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := S.fn
  implThm := "Mathri.Sinh.F32.IN.Inst.sinhf_in"
  anyMode := S.spec
  theorem_ := "Mathri.Sinh.F32.IN.Inst.S.spec"

/-! ## `coshf_in` -/

namespace C
open Mathri.Sinh.F32.CR.CellPoly.GenCosh

/-- The evaluated inputs of `coshf_cr` whose kernel result lies outside the cell, with the
binary64 checked in the cell (the same in every mode). -/
def Ein : List (ℕ × ℕ) := [
  (0x3a6f7750, 0x3ff0000070000001),
  (0xba6f7750, 0x3ff0000070000001),
  (0x3bbfffee, 0x3ff00011ffffffff),
  (0xbbbfffee, 0x3ff00011ffffffff),
  (0x3d609528, 0x3ff0062890000001),
  (0xbd609528, 0x3ff0062890000001)]

/-- The perfect hash of `Ein` (`tools/gen/common/exhash.py`). -/
def Hin : Mathri.IR.ExHash := ⟨0x070bcaa5#32, 3⟩

theorem hashIn : Ein = [] ∨ cpHashOK Hin Ein = true := Or.inr (by decide +kernel)
theorem exc : hcpExcOK .cosh Ein Mathri.TMD.coshfCellNear = true := by decide +kernel
theorem cov : hcpCover Mathri.TMD.coshfCellNear
    ((ev0 ++ ev1 ++ ev2 ++ ev3).map Prod.fst ++ Ein.map Prod.fst) = true := by decide +kernel
theorem same : hcpEvSame Ein (ev0 ++ ev1 ++ ev2 ++ ev3) = true := by decide +kernel

/-- The CellPoly program. -/
def cell : Mathri.IR.Fn1I := hcpInFn W .cosh Ein Hin "mathri_coshf_in"

theorem cellSpec (m : Mathri.IR.Mode) : CoshSpec32In (cell.runM m) :=
  hcpInCoshFn_spec ok Mathri.TMD.coshf_cell exc cov same hashIn _ m

/-- The earlier program in round-to-nearest-even, the CellPoly program in the other modes. -/
def fn : Mathri.IR.Fn1I := F32.dualInFn "mathri_coshf_in"
  (coshfOuterFn true InstRN.coshf_in.fn "coshf_in_nf_rest" "mathri_coshf_in") (coshfOuterFn true cell "coshf_in_nf_dir" "mathri_coshf_in")

theorem spec (m : Mathri.IR.Mode) : CoshSpec32In (fn.runM m) :=
  F32.dualInFn_spec _ _ ((Mathri.IR.Fn1I.runM_nearest _) ▸ coshfOuterFn_spec true
    ((Mathri.IR.Fn1I.runM_nearest _).symm ▸ InstRN.coshf_in.sound) _ _)
    (fun m _ => coshfOuterFn_spec true (cellSpec m) _ _) m

end C

/-- The enclosure of `cosh x`. -/
def coshf_in : CertifiedCoshfIn where
  fn := C.fn
  theorem_ := "Mathri.Sinh.F32.IN.Inst.coshf_in"
  sound := C.fn.runM_nearest ▸ C.spec .nearest

/-- `mathri_coshf_in` in every rounding mode. -/
def coshAny : AnyModeIn where
  F := coshfIn
  onRun f := CoshSpec32In f
  promise_iff f := by
    show CoshSpec32In f.run ↔ CoshSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := C.fn
  implThm := "Mathri.Sinh.F32.IN.Inst.coshf_in"
  anyMode := C.spec
  theorem_ := "Mathri.Sinh.F32.IN.Inst.C.spec"

/-! ## `tanhf_in` -/

namespace T
open Mathri.Sinh.F32.CR.CellPoly.GenTanh

theorem exc : hcpExcOK .tanh E Mathri.TMD.tanhfCellNear = true := excOK
theorem cov : hcpCover Mathri.TMD.tanhfCellNear
    ((ev0 ++ ev1 ++ ev2).map Prod.fst ++ E.map Prod.fst) = true := cover
theorem same : hcpEvSame E (ev0 ++ ev1 ++ ev2) = true := by decide +kernel

/-- The CellPoly program. -/
def cell : Mathri.IR.Fn1I := hcpInFn W .tanh E H "mathri_tanhf_in"

theorem cellSpec (m : Mathri.IR.Mode) : TanhSpec32In (cell.runM m) :=
  hcpInTanhFn_spec ok Mathri.TMD.tanhf_cell exc cov same hashOK _ m

/-- The CellPoly program behind the ends of a tiny and a huge `x`. -/
def fn : Mathri.IR.Fn1I := tanhfOuterFn true cell "tanhf_in_nf_rest" "mathri_tanhf_in"

theorem spec (m : Mathri.IR.Mode) : TanhSpec32In (fn.runM m) := tanhfOuterFn_spec true (cellSpec m) _ _

end T

/-- The enclosure of `tanh x`. -/
def tanhf_in : CertifiedTanhfIn where
  fn := T.fn
  theorem_ := "Mathri.Sinh.F32.IN.Inst.tanhf_in"
  sound := T.fn.runM_nearest ▸ T.spec .nearest

/-- `mathri_tanhf_in` in every rounding mode. -/
def tanhAny : AnyModeIn where
  F := tanhfIn
  onRun f := TanhSpec32In f
  promise_iff f := by
    show TanhSpec32In f.run ↔ TanhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := T.fn
  implThm := "Mathri.Sinh.F32.IN.Inst.tanhf_in"
  anyMode := T.spec
  theorem_ := "Mathri.Sinh.F32.IN.Inst.T.spec"

end Mathri.Sinh.F32.IN.Inst
