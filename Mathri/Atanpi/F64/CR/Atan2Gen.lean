/-
The correctly rounded binary64 `atan2pi`: `mathri_atan2pi_cr` (`Mathri.Atanpi.atan2pFn` with the
tiny branch `a2pTinyCRIR` and the tail `a2pTail64CRIR`) on the fast path of the binary64 `atan_cr`
(`Mathri.Atan.F64.CR.FastData`) and the accurate path of `Mathri.Atan2.F64.CR.AccData` (the tail's
`atan2` value times `1/π`, and the tiny path's `arctan(Q)/π` through `pow`'s output), with FMA and
without (`crNoFma`). It can fail (`Mathri.IR.Exp.fail`): `sound` and `noFail` rest on the axiom
`Mathri.TMD.atan2pi_tmd`; `exact`, that a run that does not fail is correctly rounded, on none.
-/
module

public import Mathri.Atanpi.F64.CR.Atan2Spec
public import Mathri.Atan2.F64.CR.AccData
public import Mathri.Atan.F64.CR.FastData
import Mathri.Atan2.F64.CR.Inst

@[expose] public section

namespace Mathri.Atanpi.F64.CR.Atan2Gen

open Mathri.IR Mathri.Atanpi FloatLib.Floats
open Mathri.Atan2 (Tiny64Ctx)

/-- The tail's accurate word program, built once (a constant) and shared by both programs. -/
def accW : Exp [.u64, .u64, .u64] .u64 := a2pAccWIR Mathri.Atan2.F64.CR.AccData.D

/-- The tiny path's word program, built once and shared. -/
def tinyW : Exp [.u64, .u64, .u64] .u64 := a2tWIR gTOut Mathri.Atan2.F64.CR.AccData.D

theorem accW_nf (ρ : Env [.u64, .u64, .u64]) :
    accW.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  a2pAccWIR_nf _ _ ρ

theorem tinyW_nf (ρ : Env [.u64, .u64, .u64]) :
    tinyW.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false :=
  a2tWIR_nf _ _ _ ρ

private theorem hK : Mathri.Atan.A64K2OK Mathri.Atan.F64.CR.FastData.W :=
  Mathri.Atan.a64K2_ok Mathri.Atan.F64.CR.FastData.inst

/-- The program with or without FMA. -/
def fn (fm : Bool) : Fn2D :=
  atan2pFn (a2pTinyCRIR fm tinyW) (a2pTail64CRIR fm Mathri.Atan.F64.CR.FastData.W accW) "mathri_atan2pi_cr"

/-- **Correct rounding** where a run does not fail, on no axiom. -/
theorem fn_exact {fm : Bool} {y x : Binary64} (hf : (fn fm).fails y x = false) (hy : F64.Fin64 y)
    (hx : F64.Fin64 x) (hy0 : F64.val y ≠ 0) (hx0 : F64.val x ≠ 0) :
    F64.Fin64 ((fn fm).run y x) ∧ F64.val ((fn fm).run y x) =
      Formats.BinaryInterchange.Model.roundAt F64.fmt (atan2piR (F64.val y) (F64.val x)) := by
  unfold fn at hf ⊢
  rw [atan2pFn_fails (fun a b ρ => a2pTinyCRIR_fails fm tinyW tinyW_nf a b ρ)
    (a2pTail64CRIR_fails _ accW accW_nf)] at hf
  rw [atan2pFn_run (a2pTinyCRIR_ok fm _) (a2pTail64CRIR_ok _ accW)]
  exact atan2piCR_exact hK Mathri.Atan2.F64.CR.AccData.inst Mathri.Atan2.F64.CR.Inst.lin hf hy hx hy0 hx0

/-- The certificate of `mathri_atan2pi_cr` with or without FMA. -/
def cert (fm : Bool) (theorem_ : String) : CertifiedAtan2piCR where
  fn := fn fm
  theorem_ := theorem_
  sound := by
    unfold fn
    rw [funext₂ (atan2pFn_run (a2pTinyCRIR_ok fm _) (a2pTail64CRIR_ok _ accW) _)]
    exact atan2piCR_sound hK Mathri.Atan2.F64.CR.AccData.inst Mathri.Atan2.F64.CR.Inst.lin
  noFail := fun y x => by
    unfold fn
    rw [atan2pFn_fails (fun a b ρ => a2pTinyCRIR_fails fm tinyW tinyW_nf a b ρ)
      (a2pTail64CRIR_fails _ accW accW_nf)]
    exact atan2piCR_noFail hK Mathri.Atan2.F64.CR.AccData.inst Mathri.Atan2.F64.CR.Inst.lin y x
  exact := fun _ _ hf hy hx hy0 hx0 => fn_exact hf hy hx hy0 hx0

/-- `mathri_atan2pi_cr` with FMA. -/
def cr : CertifiedAtan2piCR := cert true "Mathri.Atanpi.F64.CR.Atan2Gen.cr"

/-- `mathri_atan2pi_cr` without FMA. -/
def crNoFma : CertifiedAtan2piCR := cert false "Mathri.Atanpi.F64.CR.Atan2Gen.crNoFma"

end Mathri.Atanpi.F64.CR.Atan2Gen
