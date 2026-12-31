/-
The correctly rounded binary64 `acospi`: `mathri_acospi_cr`, the fast path of
`Mathri.Atanpi.acospi64CRIR` (`acos`'s pair on the square-root reduction times `1/π`, Ziv's test at
`40·2^-69`) around the cold accurate path `acospi_accurate` (`acos`'s accurate path on the data of
`Mathri.Atan.F64.CR.AccData` times `1/π`), with the axiom `Mathri.TMD.acospi_tmd`: with FMA and
without (`crNoFma`). The fast path has no branch, so the SPMD versions run the same program.
-/
module

public import Mathri.Atanpi.F64.CR.AcosSpec
public import Mathri.Atan.F64.CR.AccData
import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Atanpi.F64.CR.AcosGen

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The cold accurate path, built once and shared by both programs. -/
def body : Exp [.u64] .f64 := acospiColdIR Mathri.Atan.F64.CR.AccData.D

private theorem call_ir :
    ArcAccIR (apCall "acospi_accurate" body) (acospiColdF Mathri.Atan.F64.CR.AccData.D) :=
  apCall_ir' _ _

private theorem acc_spec : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 55 ≤ |val x| → |val x| < 1 →
    Fin64 (acospiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x)) ∧
      val (acospiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x)) = Model.roundAt fmt (acospiR (val x)) :=
  fun _ hx hlo hhi => acospiColdF_spec Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin hx hlo hhi

/-- `mathri_acospi_cr` with FMA. -/
def cr : CertifiedAcospiCR where
  fn := ⟨"mathri_acospi_cr", acospi64CRIR true (apCall "acospi_accurate" body)⟩
  theorem_ := "Mathri.Atanpi.F64.CR.AcosGen.cr"
  sound := by
    rw [acospi64CRIR_run call_ir]
    exact acospi64CRF_spec acc_spec

/-- `mathri_acospi_cr` without FMA. -/
def crNoFma : CertifiedAcospiCR where
  fn := ⟨"mathri_acospi_cr", acospi64CRIR false (apCall "acospi_accurate" body)⟩
  theorem_ := "Mathri.Atanpi.F64.CR.AcosGen.crNoFma"
  sound := by
    rw [acospi64CRIR_run call_ir]
    exact acospi64CRF_spec acc_spec

end Mathri.Atanpi.F64.CR.AcosGen
