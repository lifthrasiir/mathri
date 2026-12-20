/-
The correctly rounded binary64 `asinpi`: `mathri_asinpi_cr`, the fast path of
`Mathri.Atanpi.asinpi64CRIR` (`asin`'s pair on the square-root reduction times `1/π`, Ziv's test at
`2^-62`) around the cold accurate path `asinpi_accurate` (the tiny path below `2^-60`, `asin`'s
accurate path on the data of `Mathri.Atan.F64.CR.AccData` times `1/π` above), with the axiom
`Mathri.TMD.asinpi_tmd`: with FMA and without (`crNoFma`). The fast path has no branch, so the SPMD
versions run the same program.
-/
module

public import Mathri.Atanpi.F64.CR.AsinSpec
public import Mathri.Atan.F64.CR.AccData
import Mathri.Atan.F64.CR.Inst

@[expose] public section

namespace Mathri.Atanpi.F64.CR.AsinGen

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The cold accurate path, built once and shared by both programs. -/
def body : Exp [.u64] .f64 := asinpiColdIR Mathri.Atan.F64.CR.AccData.D

private theorem call_ir :
    ArcAccIR (apCall "asinpi_accurate" body) (asinpiColdF Mathri.Atan.F64.CR.AccData.D) :=
  apCall_ir' _ _

private theorem acc_spec : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 →
    Fin64 (asinpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x)) ∧
      val (asinpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x)) = Model.roundAt fmt (asinpiR (val x)) :=
  fun _ hx hw => asinpiColdF_spec Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin hx hw

private theorem acc_zero : ∀ x : Binary64, Fin64 x → val x = 0 →
    asinpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x) = x :=
  fun _ hx h0 => asinpiColdF_zero Mathri.Atan.F64.CR.AccData.D hx h0 false

/-- `mathri_asinpi_cr` with FMA. -/
def cr : CertifiedAsinpiCR where
  fn := ⟨"mathri_asinpi_cr", asinpi64CRIR true (apCall "asinpi_accurate" body)⟩
  theorem_ := "Mathri.Atanpi.F64.CR.AsinGen.cr"
  sound := by
    rw [asinpi64CRIR_run call_ir]
    exact asinpi64CRF_spec acc_spec acc_zero

/-- `mathri_asinpi_cr` without FMA. -/
def crNoFma : CertifiedAsinpiCR where
  fn := ⟨"mathri_asinpi_cr", asinpi64CRIR false (apCall "asinpi_accurate" body)⟩
  theorem_ := "Mathri.Atanpi.F64.CR.AsinGen.crNoFma"
  sound := by
    rw [asinpi64CRIR_run call_ir]
    exact asinpi64CRF_spec acc_spec acc_zero

end Mathri.Atanpi.F64.CR.AsinGen
