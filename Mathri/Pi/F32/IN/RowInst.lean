/-
`mathri_sinpif_in`, `mathri_cospif_in` and `mathri_tanpif_in` in every rounding mode, in scalar code with FMA: in
round-to-nearest-even the program of `Mathri.Pi.F32.IN.WideInst`, in the other modes the row kernels with a margin
(`Mathri.Pi.F32.IN.RowAny`), and the CellPoly programs of `Mathri.Pi.F32.IN.AnyInst` where that is too small.
-/
module

public import Mathri.Pi.F32.IN.RowAny
public import Mathri.Pi.F32.IN.WideInst

@[expose] public section

namespace Mathri.Pi.F32.IN.RowInst

open Mathri.IR Mathri.Pi Mathri.Pi.AnyRow Mathri.Pi.F32.IN.WideInst

/-! ## `sinpif` -/

/-- What runs outside round-to-nearest. -/
def sinRow : Fn1I :=
  ⟨"mathri_sinpif_in", inIR .sin (.any 6 3) kSin (hiOf .sin) AnyInst.sinCell "sinpif_in_any_slow"⟩

theorem sinRow_ok (m : Mode) : PiSpec32In .sin (sinRow.runM m) :=
  sinIn_spec _ _ (any_sRed_sin m) (sinCell_ok m)

def sinFn : Fn1I := dual .sin (sinG false) "pi32_sin_p3" Inst.sinpif_in.fn sinRow "sinpif_in_slow" "mathri_sinpif_in"

theorem sinSpec (m : Mode) : PiSpec32In .sin (sinFn.runM m) :=
  dual_spec (by norm_num) (sinG_on false) Inst.sinpif_in.sound sinRow_ok _ _ _ m

def sinpif_in : CertifiedPi32In where
  which := .sin
  fn := sinFn
  theorem_ := "Mathri.Pi.F32.IN.RowInst.sinpif_in"
  axiom_ := "Mathri.TMD.sinpif_in_tmd, Mathri.TMD.sinpif_cell"
  sound := sinFn.runM_nearest ▸ sinSpec .nearest

/-- `mathri_sinpif_in` in every rounding mode. -/
def sinAny : AnyModeIn :=
  anyOf .sin sinFn "Mathri.Pi.F32.IN.RowInst.sinpif_in" "Mathri.Pi.F32.IN.RowInst.sinSpec" sinSpec

/-! ## `cospif` -/

/-- What runs outside round-to-nearest. -/
def cosRow : Fn1I :=
  ⟨"mathri_cospif_in", inIR .cos (.anyO 6 3 32#32) kSin (hiOf .cos) AnyInst.cosCell "cospif_in_any_slow"⟩

theorem cosRow_ok (m : Mode) : PiSpec32In .cos (cosRow.runM m) :=
  cosIn_spec _ _ (any_sRed_cos m) (cosCell_ok m)

def cosFn : Fn1I := dual .cos (cosG false) "pi32_cos_p3" Inst.cospif_in.fn cosRow "cospif_in_slow" "mathri_cospif_in"

theorem cosSpec (m : Mode) : PiSpec32In .cos (cosFn.runM m) :=
  dual_spec (by norm_num) (cosG_on false) Inst.cospif_in.sound cosRow_ok _ _ _ m

def cospif_in : CertifiedPi32In where
  which := .cos
  fn := cosFn
  theorem_ := "Mathri.Pi.F32.IN.RowInst.cospif_in"
  axiom_ := "Mathri.TMD.cospif_in_tmd, Mathri.TMD.cospif_cell"
  sound := cosFn.runM_nearest ▸ cosSpec .nearest

/-- `mathri_cospif_in` in every rounding mode. -/
def cosAny : AnyModeIn :=
  anyOf .cos cosFn "Mathri.Pi.F32.IN.RowInst.cospif_in" "Mathri.Pi.F32.IN.RowInst.cosSpec" cosSpec

/-! ## `tanpif` -/

/-- What runs outside round-to-nearest. -/
def tanRow : Fn1I :=
  ⟨"mathri_tanpif_in", inIR .tan (.any 7 2) kTan (hiOf .tan) AnyInst.tanCell "tanpif_in_any_slow"⟩

theorem tanRow_ok (m : Mode) : PiSpec32In .tan (tanRow.runM m) :=
  tanIn_spec _ _ (any_tRed m) (tanCell_ok m)

def tanFn : Fn1I := dual .tan (tanG false) "pi32_tan_p2" Inst.tanpif_in.fn tanRow "tanpif_in_slow" "mathri_tanpif_in"

theorem tanSpec (m : Mode) : PiSpec32In .tan (tanFn.runM m) :=
  dual_spec (by norm_num) (tanG_on false) Inst.tanpif_in.sound tanRow_ok _ _ _ m

def tanpif_in : CertifiedPi32In where
  which := .tan
  fn := tanFn
  theorem_ := "Mathri.Pi.F32.IN.RowInst.tanpif_in"
  axiom_ := "Mathri.TMD.tanpif_in_tmd, Mathri.TMD.tanpif_cell"
  sound := tanFn.runM_nearest ▸ tanSpec .nearest

/-- `mathri_tanpif_in` in every rounding mode. -/
def tanAny : AnyModeIn :=
  anyOf .tan tanFn "Mathri.Pi.F32.IN.RowInst.tanpif_in" "Mathri.Pi.F32.IN.RowInst.tanSpec" tanSpec

end Mathri.Pi.F32.IN.RowInst
