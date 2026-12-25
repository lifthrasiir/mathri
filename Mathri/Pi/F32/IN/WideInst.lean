/-
`mathri_sinpif_in`, `mathri_cospif_in` and `mathri_tanpif_in` in every rounding mode, with FMA and
without. In round-to-nearest-even: the neighbour test on a table-free binary64 kernel within `2^3` ulps
(`2^2` for `tanpi`), which fails on about one input in `2^23`, and the zeros and the poles, run the
programs of `Mathri.Pi.F32.IN.Inst` (`Mathri.Pi.wideInFn`). In the other modes: the CellPoly programs of
`Mathri.Pi.F32.IN.AnyInst`.
-/
module

public import Mathri.Pi.F32.Wide
public import Mathri.Pi.F32.IN.AnyInst
public import Mathri.Pi.F64.P2.Inst
public import Mathri.Pi.F64.P3.Inst

@[expose] public section

namespace Mathri.Pi.F32.IN.WideInst

open Mathri.IR Mathri.Pi

/-- The program: `g` within `2^3` ulps, `gname` its C name, `slow` and `cell` those of `AnyInst`. -/
def dual (g : Fn1D) (gname : String) (slow cell : Fn1I) (sname name : String) : Fn1I :=
  F32.dualInFn name (wideInFn g gname slow sname name) cell

theorem dual_spec {w : PiFn} {g : Fn1D} {p : ℤ} (hp : p ≤ 3) (h : PiSpec64 w g.run (some p)) {slow cell : Fn1I}
    (hs : PiSpec32In w slow.run) (hc : ∀ m, PiSpec32In w (cell.runM m)) (gname sname name : String) (m : Mode) :
    PiSpec32In w ((dual g gname slow cell sname name).runM m) :=
  F32.dualInFn_spec _ _ (wideInFn_spec hp h hs gname sname name) (fun m _ => hc m) m

theorem sinCell_ok (m : Mode) : PiSpec32In .sin (AnyInst.sinCell.runM m) :=
  pcInSinFn_spec Mathri.Pi.F32.CR.CellPoly.GenSin.ok Mathri.TMD.sinpif_cell AnyInst.sinOK _ m

theorem cosCell_ok (m : Mode) : PiSpec32In .cos (AnyInst.cosCell.runM m) :=
  pcInCosFn_spec Mathri.Pi.F32.CR.CellPoly.GenCos.ok Mathri.TMD.cospif_cell AnyInst.cosOK _ m

theorem tanCell_ok (m : Mode) : PiSpec32In .tan (AnyInst.tanCell.runM m) :=
  ptInTanFn_spec Mathri.Pi.F32.CR.CellPoly.GenTan.ok AnyInst.tanLo
    Mathri.Pi.F32.CR.CellPoly.GenTan.hashOK Mathri.TMD.tanpif_cell _ m

/-- An entry of `AnyModeIn`. -/
def anyOf (w : PiFn) (f : Fn1I) (implThm thm : String) (h : ∀ m, PiSpec32In w (f.runM m)) : AnyModeIn where
  F := pi32In w
  onRun f := PiSpec32In w f
  promise_iff f := by
    show PiSpec32In w f.run ↔ PiSpec32In w (f.runM .nearest)
    rw [f.runM_nearest]
  fn := f
  implThm := implThm
  anyMode := h
  theorem_ := thm

/-! ## `sinpif` -/

def sinFn : Fn1I := dual F64.P3.Inst.sinpi_p3.fn "pi64_sin_p3" Inst.sinpif_in.fn AnyInst.sinCell
  "sinpif_in_slow" "mathri_sinpif_in"
def sinFnNoFma : Fn1I := dual F64.P3.Inst.sinpi_p3NoFma.fn "pi64_sin_p3_nf" Inst.sinpif_in.fn AnyInst.sinCell
  "sinpif_in_slow" "mathri_sinpif_in"

theorem sinSpec (m : Mode) : PiSpec32In .sin (sinFn.runM m) :=
  dual_spec le_rfl F64.P3.Inst.sinpi_p3.sound Inst.sinpif_in.sound sinCell_ok _ _ _ m
theorem sinSpecNoFma (m : Mode) : PiSpec32In .sin (sinFnNoFma.runM m) :=
  dual_spec le_rfl F64.P3.Inst.sinpi_p3NoFma.sound Inst.sinpif_in.sound sinCell_ok _ _ _ m

/-- The enclosure of `sin(πx)`. -/
def sinpif_in : CertifiedPi32In where
  which := .sin
  fn := sinFn
  theorem_ := "Mathri.Pi.F32.IN.WideInst.sinpif_in"
  axiom_ := "Mathri.TMD.sinpif_in_tmd, Mathri.TMD.sinpif_cell"
  sound := sinFn.runM_nearest ▸ sinSpec .nearest

def sinpif_inNoFma : CertifiedPi32In where
  which := .sin
  fn := sinFnNoFma
  theorem_ := "Mathri.Pi.F32.IN.WideInst.sinpif_inNoFma"
  axiom_ := "Mathri.TMD.sinpif_in_tmd, Mathri.TMD.sinpif_cell"
  sound := sinFnNoFma.runM_nearest ▸ sinSpecNoFma .nearest

/-- `mathri_sinpif_in` in every rounding mode. -/
def sinAny : AnyModeIn :=
  anyOf .sin sinFn "Mathri.Pi.F32.IN.WideInst.sinpif_in" "Mathri.Pi.F32.IN.WideInst.sinSpec" sinSpec
def sinAnyNoFma : AnyModeIn :=
  anyOf .sin sinFnNoFma "Mathri.Pi.F32.IN.WideInst.sinpif_inNoFma" "Mathri.Pi.F32.IN.WideInst.sinSpecNoFma"
    sinSpecNoFma

/-! ## `cospif` -/

def cosFn : Fn1I := dual F64.P3.Inst.cospi_p3.fn "pi64_cos_p3" Inst.cospif_in.fn AnyInst.cosCell
  "cospif_in_slow" "mathri_cospif_in"
def cosFnNoFma : Fn1I := dual F64.P3.Inst.cospi_p3NoFma.fn "pi64_cos_p3_nf" Inst.cospif_in.fn AnyInst.cosCell
  "cospif_in_slow" "mathri_cospif_in"

theorem cosSpec (m : Mode) : PiSpec32In .cos (cosFn.runM m) :=
  dual_spec le_rfl F64.P3.Inst.cospi_p3.sound Inst.cospif_in.sound cosCell_ok _ _ _ m
theorem cosSpecNoFma (m : Mode) : PiSpec32In .cos (cosFnNoFma.runM m) :=
  dual_spec le_rfl F64.P3.Inst.cospi_p3NoFma.sound Inst.cospif_in.sound cosCell_ok _ _ _ m

/-- The enclosure of `cos(πx)`. -/
def cospif_in : CertifiedPi32In where
  which := .cos
  fn := cosFn
  theorem_ := "Mathri.Pi.F32.IN.WideInst.cospif_in"
  axiom_ := "Mathri.TMD.cospif_in_tmd, Mathri.TMD.cospif_cell"
  sound := cosFn.runM_nearest ▸ cosSpec .nearest

def cospif_inNoFma : CertifiedPi32In where
  which := .cos
  fn := cosFnNoFma
  theorem_ := "Mathri.Pi.F32.IN.WideInst.cospif_inNoFma"
  axiom_ := "Mathri.TMD.cospif_in_tmd, Mathri.TMD.cospif_cell"
  sound := cosFnNoFma.runM_nearest ▸ cosSpecNoFma .nearest

/-- `mathri_cospif_in` in every rounding mode. -/
def cosAny : AnyModeIn :=
  anyOf .cos cosFn "Mathri.Pi.F32.IN.WideInst.cospif_in" "Mathri.Pi.F32.IN.WideInst.cosSpec" cosSpec
def cosAnyNoFma : AnyModeIn :=
  anyOf .cos cosFnNoFma "Mathri.Pi.F32.IN.WideInst.cospif_inNoFma" "Mathri.Pi.F32.IN.WideInst.cosSpecNoFma"
    cosSpecNoFma

/-! ## `tanpif` -/

def tanFn : Fn1I := dual F64.P2.Inst.tanpi_p2.fn "pi64_tan_p2" Inst.tanpif_in.fn AnyInst.tanCell
  "tanpif_in_slow" "mathri_tanpif_in"
def tanFnNoFma : Fn1I := dual F64.P2.Inst.tanpi_p2NoFma.fn "pi64_tan_p2_nf" Inst.tanpif_in.fn AnyInst.tanCell
  "tanpif_in_slow" "mathri_tanpif_in"

theorem tanSpec (m : Mode) : PiSpec32In .tan (tanFn.runM m) :=
  dual_spec (by norm_num) F64.P2.Inst.tanpi_p2.sound Inst.tanpif_in.sound tanCell_ok _ _ _ m
theorem tanSpecNoFma (m : Mode) : PiSpec32In .tan (tanFnNoFma.runM m) :=
  dual_spec (by norm_num) F64.P2.Inst.tanpi_p2NoFma.sound Inst.tanpif_in.sound tanCell_ok _ _ _ m

/-- The enclosure of `tan(πx)`. -/
def tanpif_in : CertifiedPi32In where
  which := .tan
  fn := tanFn
  theorem_ := "Mathri.Pi.F32.IN.WideInst.tanpif_in"
  axiom_ := "Mathri.TMD.tanpif_in_tmd, Mathri.TMD.tanpif_cell"
  sound := tanFn.runM_nearest ▸ tanSpec .nearest

def tanpif_inNoFma : CertifiedPi32In where
  which := .tan
  fn := tanFnNoFma
  theorem_ := "Mathri.Pi.F32.IN.WideInst.tanpif_inNoFma"
  axiom_ := "Mathri.TMD.tanpif_in_tmd, Mathri.TMD.tanpif_cell"
  sound := tanFnNoFma.runM_nearest ▸ tanSpecNoFma .nearest

/-- `mathri_tanpif_in` in every rounding mode. -/
def tanAny : AnyModeIn :=
  anyOf .tan tanFn "Mathri.Pi.F32.IN.WideInst.tanpif_in" "Mathri.Pi.F32.IN.WideInst.tanSpec" tanSpec
def tanAnyNoFma : AnyModeIn :=
  anyOf .tan tanFnNoFma "Mathri.Pi.F32.IN.WideInst.tanpif_inNoFma" "Mathri.Pi.F32.IN.WideInst.tanSpecNoFma"
    tanSpecNoFma

end Mathri.Pi.F32.IN.WideInst
