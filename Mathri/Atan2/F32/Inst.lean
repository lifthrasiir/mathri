/-
The binary32 `atan2` (`Mathri.Atan2.F32.Fn`) on the core of `Mathri.Atan.F32.Data`:
`mathri_atan2f_p0`, faithful in every rounding mode with no axiom (`Mathri.Atan2.F32.AnyMode`),
and `mathri_atan2f_cr`, correctly rounded with the axiom `Mathri.TMD.atan2f_tmd` (Ziv's test,
then the accurate path of `Mathri.Atan2.F32.CR.Lin` on the data of `Mathri.Atan.F64.CR.AccData`).
-/
module

public import Mathri.Atan2.F32.Spec
public import Mathri.Atan2.F32.AnyMode.Spec
public import Mathri.Atan2.F32.CR.Spec
public import Mathri.Atan.F32.Data
public import Mathri.Atan.F64.CR.AccData
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Atan2.F32.Inst

open Mathri.Atan2 Mathri.Atan.F32.Data
open Mathri.F64 (d64 f64w wOne64 bits64)

def atan2f_p0 : CertifiedAtan2f where
  fn := atan2fFnW W "mathri_atan2f_p0"
  p := 0
  theorem_ := "Mathri.Atan2.F32.Inst.atan2f_p0"
  sound := atan2fFnW_p0_rn inst _

/-- `mathri_atan2f_p0` keeps its promise in every rounding mode. -/
theorem atan2f_p0_any (m : Mathri.IR.Mode) : Atan2Spec32 (atan2f_p0.fn.runM m) 0 :=
  atan2fFnW_p0 m inst _

/-- The clamp (`r = π/2` or `π`) passes Ziv's test. -/
theorem clamp_ziv : ∀ xpos inv : Bool, (xpos = true → inv = true) →
    zivPass (a2fR W xpos inv (f64w 0)) = true := by
  intro xpos inv h
  cases xpos <;> cases inv
  · decide +kernel
  · decide +kernel
  · simp at h
  · decide +kernel

def atan2f_cr : CertifiedAtan2fCR where
  fn := atan2fFn W (a2fTailCRIR Mathri.Atan.F64.CR.AccData.D) "mathri_atan2f_cr"
  theorem_ := "Mathri.Atan2.F32.Inst.atan2f_cr"
  sound := by
    have h : (atan2fFn W (a2fTailCRIR Mathri.Atan.F64.CR.AccData.D) "mathri_atan2f_cr").run =
        atan2fG (a2fGen W (a2fTailCR (fun w => FloatLib.Floats.ExecFloat.Binary.ofNatBits w)
          Mathri.Atan.F64.CR.AccData.D)) :=
      funext fun y => funext fun x => atan2fFn_run W (a2fTailCR_ok _ _) _ y x
    rw [h]
    exact atan2fG_cr _ inst Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin clamp_ziv

end Mathri.Atan2.F32.Inst
