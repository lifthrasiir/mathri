/-
`mathri_atan2pif_cr`, the correctly rounded binary32 `atan2pi` (axiom `Mathri.TMD.atan2pif_tmd`):
the program of `Mathri.Atanpi.F32.CR.Atan2Fn` on the core of `Mathri.Atan.F32.Data` and the
accurate path on the data of `Mathri.Atan.F64.CR.AccData`. It has no FMA. The directed rounding
modes come from `mathri_atan2pif_in` (`Mathri.Atanpi.F32.IN.Atan2Gen`).
-/
module

public import Mathri.Atanpi.F32.CR.Atan2Spec
public import Mathri.Atan.F32.Data
public import Mathri.Atan.F64.CR.AccData
import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Atanpi.F32.CR.Atan2Gen

open Mathri.Atanpi Mathri.Atan.F32.Data

/-- `mathri_atan2pif_cr`. -/
def cr : CertifiedAtan2pifCR where
  fn := atan2pifCRFn W Mathri.Atan.F64.CR.AccData.D "mathri_atan2pif_cr"
  theorem_ := "Mathri.Atanpi.F32.CR.Atan2Gen.cr"
  sound := by
    have h : (atan2pifCRFn W Mathri.Atan.F64.CR.AccData.D "mathri_atan2pif_cr").run =
        atan2pfG (a2pGenA W (a2pTailCR (a2pFb Mathri.Atan.F64.CR.AccData.D))) :=
      funext fun y => funext fun x => atan2pifCRFn_run W _ _ y x
    rw [h]
    exact atan2pfG_cr inst Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin

end Mathri.Atanpi.F32.CR.Atan2Gen
