/-
`mathri_sinpif_cr`, `mathri_cospif_cr` and `mathri_tanpif_cr` for every rounding mode (docs/pif.md,
"Every rounding mode"): the table programs of `Mathri.Pi.F32.Inst` in round-to-nearest-even, the
CellPoly programs (`GenSin`, `GenCos`, `GenTan`) in the other modes, one MathriIR program each
(`Mathri.F32.dualFn`). Each keeps `SinPiSpec32RM m` (`CosPiSpec32RM m`, `TanPiSpec32RM m`) in
every mode `m`, under two axioms: the table program's `Mathri.TMD.sinpif_tmd` (`cospif_tmd`,
`tanpif_tmd`), which `MathriTMD` proves, and the CellPoly program's `Mathri.TMD.sinpif_cell`
(`cospif_cell`, `tanpif_cell`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Dual
public import Mathri.Pi.F32.CR.CellPoly.GenSin
public import Mathri.Pi.F32.CR.CellPoly.GenCos
public import Mathri.Pi.F32.CR.CellPoly.GenTan
public import Mathri.Pi.F32.Inst

@[expose] public section

namespace Mathri.Pi.F32.CR.CellPoly.Inst

open Mathri.Pi Mathri

/-- `mathri_sinpif_cr`: the table program to nearest-even, `GenSin`'s otherwise. -/
def sinpif_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_sinpif_cr" Mathri.Pi.F32.Inst.sinpif_cr.fn GenSin.fn

/-- **`mathri_sinpif_cr` is correctly rounded in every rounding mode.** -/
theorem sinpif_spec (m : Mathri.IR.Mode) : SinPiSpec32RM m (sinpif_fn.runM m) :=
  pcDual_sin _ Mathri.Pi.F32.Inst.sinpif_cr.sound GenSin.spec m

/-- `mathri_sinpif_cr` in round-to-nearest, as the family promises. -/
def sinpif_cr : CertifiedPi32 where
  which := .sin
  fn := sinpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.CellPoly.Inst.sinpif_spec"
  axiom_ := some "Mathri.TMD.sinpif_tmd, Mathri.TMD.sinpif_cell"
  sound := (funext sinpif_fn.runM_nearest : sinpif_fn.runM .nearest = sinpif_fn.run) ▸
    sinPiSpec32_of_RM (sinpif_spec .nearest)

/-- `mathri_cospif_cr`: the table program to nearest-even, `GenCos`'s otherwise. -/
def cospif_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_cospif_cr" Mathri.Pi.F32.Inst.cospif_cr.fn GenCos.fn

/-- **`mathri_cospif_cr` is correctly rounded in every rounding mode.** -/
theorem cospif_spec (m : Mathri.IR.Mode) : CosPiSpec32RM m (cospif_fn.runM m) :=
  pcDual_cos _ Mathri.Pi.F32.Inst.cospif_cr.sound GenCos.spec m

/-- `mathri_cospif_cr` in round-to-nearest, as the family promises. -/
def cospif_cr : CertifiedPi32 where
  which := .cos
  fn := cospif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.CellPoly.Inst.cospif_spec"
  axiom_ := some "Mathri.TMD.cospif_tmd, Mathri.TMD.cospif_cell"
  sound := (funext cospif_fn.runM_nearest : cospif_fn.runM .nearest = cospif_fn.run) ▸
    cosPiSpec32_of_RM (cospif_spec .nearest)

/-- `mathri_tanpif_cr`: the table program to nearest-even, `GenTan`'s otherwise. -/
def tanpif_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_tanpif_cr" Mathri.Pi.F32.Inst.tanpif_cr.fn GenTan.fn

/-- **`mathri_tanpif_cr` is correctly rounded in every rounding mode.** -/
theorem tanpif_spec (m : Mathri.IR.Mode) : TanPiSpec32RM m (tanpif_fn.runM m) :=
  pcDual_tan _ Mathri.Pi.F32.Inst.tanpif_cr.sound GenTan.spec m

/-- `mathri_tanpif_cr` in round-to-nearest, as the family promises. -/
def tanpif_cr : CertifiedPi32 where
  which := .tan
  fn := tanpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.CellPoly.Inst.tanpif_spec"
  axiom_ := some "Mathri.TMD.tanpif_tmd, Mathri.TMD.tanpif_cell"
  sound := (funext tanpif_fn.runM_nearest : tanpif_fn.runM .nearest = tanpif_fn.run) ▸
    tanPiSpec32_of_RM (tanpif_spec .nearest)

end Mathri.Pi.F32.CR.CellPoly.Inst
