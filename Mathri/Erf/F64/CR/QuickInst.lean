/-
`mathri_erf_cr` with FMA with the trivial results in front of its call for the inputs outside its rows
(`Mathri.Erf.erfRowLinFn`): `Mathri.Erf.F64.CR.Row.Gen` with the block, under the same C name; and, in the other
rounding modes, its own program in the caller's mode (`Mathri.Erf.erfRowDirFn`).
-/
module

public import Mathri.Erf.F64.CR.Any
public import Mathri.Erf.F64.AnyMode.Cert
public import Mathri.Erf.F64.CR.Row.Gen

@[expose] public section

namespace Mathri.Erf.F64.CR.QuickInst

open Mathri.Erf Mathri.F64
open Mathri.Erf.F64.Row

/-- `mathri_erf_cr`, with FMA. -/
def fn : Mathri.IR.Fn1D := 
  erfRowDirFn true Data.T "erf_cr_slow" "erf_cr_far" "erf_cr_dir" GenFma.fn (erfDirFn Data.T "erf_cr_slow" GenFma.fn)
    "mathri_erf_cr"

theorem rows_ok : NfRowsOK true Data.T :=
  ⟨AnyMode.Cert.cells, 8, 100, 16, 1 / 2 ^ 66, AnyMode.Cert.z⟩

/-- **It rounds `erf x` in every rounding mode `m`**, on the axiom `Mathri.TMD.erf_tmd`. -/
theorem isRound (m : Mathri.IR.Mode) {x : FloatLib.Floats.Binary64} (hx : Fin64 x)
    (h0 : FloatLib.Numerics.erf (val x) ≠ 0) :
    IsRound m (FloatLib.Numerics.erf (val x)) (fn.runM m x) :=
  erfRowDir_isRound true Cert.ok rows_ok GenFma.isRound _ _ _ _ m hx h0

/-- It in round-to-nearest, as the family promises; no run fails. -/
def cr : CertifiedErfCR where
  fn := fn
  theorem_ := "Mathri.Erf.F64.CR.QuickInst.cr"
  sound := erfRowDir_spec true Cert.ok GenFma.cr.sound _ _ _ _ _
  noFail := erfRowDirFn_noFail true _ _ _ _ _ _ GenFma.cr.noFail

end Mathri.Erf.F64.CR.QuickInst
