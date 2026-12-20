/-
`mathri_atan2pif_in`, the strict enclosure of the binary32 `atan2pi` (axiom
`Mathri.TMD.atan2pif_tmd`): the program of `Mathri.Atanpi.F32.CR.Atan2Fn` on the core of
`Mathri.Atan.F32.Data` and the accurate path on the data of `Mathri.Atan.F64.CR.AccData`. It gives
`mathri_atan2pif_cr` its directed rounding modes.
-/
module

public import Mathri.Atanpi.F32.CR.Atan2Spec
public import Mathri.Atan.F32.Data
public import Mathri.Atan.F64.CR.AccData
import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Atanpi.F32.IN.Atan2Gen

open Mathri.Atanpi Mathri.Atan.F32.Data

/-- The program. -/
def fn : Mathri.IR.Fn2I := atan2pifInFn W Mathri.Atan.F64.CR.AccData.D "mathri_atan2pif_in"

theorem fn_spec : Atan2piSpec32In fn.run := by
  have h : fn.run = fun y x =>
      ((atan2pfGI (a2pGenA W (a2pTailIn (a2pFb Mathri.Atan.F64.CR.AccData.D))) y x).1,
        (atan2pfGI (a2pGenA W (a2pTailIn (a2pFb Mathri.Atan.F64.CR.AccData.D))) y x).2.1) :=
    funext fun y => funext fun x => atan2pifInFn_run W _ _ y x
  rw [h]
  exact atan2pfGI_in inst Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin

/-- `mathri_atan2pif_in`. -/
def certified : CertifiedAtan2pifIn where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.IN.Atan2Gen.fn_spec"
  sound := fn_spec

end Mathri.Atanpi.F32.IN.Atan2Gen
