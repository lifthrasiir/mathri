/-
The binary64 `atan2pi_in`: `mathri_atan2pi_in` (`Mathri.Atanpi.atan2pInFn` with the tiny branch
`a2pTinyInIR` and the tail `a2pTail64InIR`) on the fast path of the binary64 `atan_cr`
(`Mathri.Atan.F64.CR.FastData`) and the accurate path of `Mathri.Atan2.F64.CR.AccData` with the
truncating output (the tail's `atan2` value times `1/π`, and the tiny path's `arctan(Q)/π` through
`pow`'s interval output), with FMA and without (`atan2pi_inNoFma`). Its promise rests on the axiom
`Mathri.TMD.atan2pi_in_tmd`.
-/
module

public import Mathri.Atanpi.F64.IN.Atan2Spec
public import Mathri.Atan2.F64.CR.AccData
public import Mathri.Atan.F64.CR.FastData
import Mathri.Atan2.F64.CR.Inst

@[expose] public section

namespace Mathri.Atanpi.F64.IN.Atan2Gen

open Mathri.IR Mathri.Atanpi FloatLib.Floats

/-- The tail's accurate word program, built once (a constant) and shared by both programs. -/
def accW : Exp [.u64, .u64, .u64] .u64 := a2pAccInWIR Mathri.Atan2.F64.CR.AccData.D

/-- The tiny path's word program, built once and shared. -/
def tinyW : Exp [.u64, .u64, .u64] .u64 := a2tWIR gTOutIn Mathri.Atan2.F64.CR.AccData.D

private theorem hK : Mathri.Atan.A64K2OK Mathri.Atan.F64.CR.FastData.W :=
  Mathri.Atan.a64K2_ok Mathri.Atan.F64.CR.FastData.inst

/-- The certificate of `mathri_atan2pi_in` with or without FMA. -/
def cert (fm : Bool) (theorem_ : String) : CertifiedAtan2piIn where
  fn := atan2pInFn (a2pTinyInIR fm tinyW) (a2pTail64InIR fm Mathri.Atan.F64.CR.FastData.W accW)
    "mathri_atan2pi_in"
  theorem_ := theorem_
  sound := by
    rw [funext₂ (atan2pInFn_run (a2pTinyInIR_ok fm _) (a2pTail64InIR_ok _ accW) _)]
    exact atan2piIn_sound hK Mathri.Atan2.F64.CR.AccData.inst Mathri.Atan2.F64.CR.Inst.lin

/-- `mathri_atan2pi_in` with FMA. -/
def atan2pi_in : CertifiedAtan2piIn := cert true "Mathri.Atanpi.F64.IN.Atan2Gen.atan2pi_in"

/-- `mathri_atan2pi_in` without FMA. -/
def atan2pi_inNoFma : CertifiedAtan2piIn :=
  cert false "Mathri.Atanpi.F64.IN.Atan2Gen.atan2pi_inNoFma"

end Mathri.Atanpi.F64.IN.Atan2Gen
