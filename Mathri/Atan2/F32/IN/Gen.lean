/-
`mathri_atan2f_in`, the enclosure of the binary32 `atan2` (`Mathri.Atan2.atan2fGI_spec`, axiom
`Mathri.TMD.atan2f_in_tmd`): the program of `Mathri.Atan2.F32.IN.Fn` on the core of
`Mathri.Atan.F32.Data` and the accurate path on the data of `Mathri.Atan.F64.CR.AccData`.
-/
module

public import Mathri.Atan2.F32.IN.Spec
public import Mathri.Atan2.Promise
public import Mathri.Atan.F32.Data
public import Mathri.Atan.F64.CR.AccData
public import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Atan2.F32.IN.Gen

open Mathri.Atan2 Mathri.Atan.F32.Data
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- The clamp (`r = π/2` or `π`) passes the gate. -/
private theorem clamp_gate : ∀ xpos inv : Bool, (xpos = true → inv = true) →
    a2fGate (a2fR W xpos inv (f64w 0)) = true := by
  intro xpos inv h
  cases xpos <;> cases inv
  · decide +kernel
  · decide +kernel
  · simp at h
  · decide +kernel

/-- The program. -/
def fn : Mathri.IR.Fn2I := atan2fInFn W Mathri.Atan.F64.CR.AccData.D "mathri_atan2f_in"

theorem fn_spec : Atan2Spec32In fn.run := by
  have h : fn.run = fun y x =>
      ((atan2fGI (a2fGenA W a2fTinyIn (a2fTailIn (fun w => FloatLib.Floats.ExecFloat.Binary.ofNatBits w)
        Mathri.Atan.F64.CR.AccData.D)) y x).1,
       (atan2fGI (a2fGenA W a2fTinyIn (a2fTailIn (fun w => FloatLib.Floats.ExecFloat.Binary.ofNatBits w)
        Mathri.Atan.F64.CR.AccData.D)) y x).2.1) :=
    funext fun y => funext fun x => atan2fInFn_run W _ _ y x
  rw [h]
  exact atan2fGI_spec inst Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin clamp_gate

/-- The enclosure. -/
def certified : CertifiedAtan2fIn where
  fn := fn
  theorem_ := "Mathri.Atan2.atan2fGI_spec"
  sound := fn_spec

end Mathri.Atan2.F32.IN.Gen
