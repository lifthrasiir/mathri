/-
The correctly rounded binary64 `atanpi`: `mathri_atanpi_cr`, the fast path of
`Mathri.Atanpi.atanpi64CRIR` (`atan`'s pair on the words of `Mathri.Atan.F64.CR.FastData` times
`1/π`, Ziv's test at `2^-62`) around the cold accurate path `atanpi_accurate` (`atan`'s accurate
path on the data of `Mathri.Atan.F64.CR.AccData` times `1/π`, and the tiny path below `2^-60`),
with the axiom `Mathri.TMD.atanpi_tmd`: with FMA and without (`crNoFma`), each with the program
its SPMD versions run (`…_spmd`).
-/
module

public import Mathri.Atanpi.F64.CR.Spec
public import Mathri.Atan.F64.CR.AccData
public import Mathri.Atan.F64.CR.FastData
public import Mathri.Atan.F64.CR.Inst
public import Mathri.Atanpi.F64.TnFn
import Mathri.Atanpi.F64.TnSpec

@[expose] public section

namespace Mathri.Atanpi.F64.CR.Gen

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The cold accurate path, built once and shared by the four programs. -/
def body : Exp [.u64] .f64 := atanpiColdIR Mathri.Atan.F64.CR.AccData.D

theorem call_ir : ArcAccIR (apCall "atanpi_accurate" body) (atanpiColdF Mathri.Atan.F64.CR.AccData.D) :=
  apCall_ir Mathri.Atan.F64.CR.AccData.D "atanpi_accurate"

theorem acc_spec : ∀ x : Binary64, Fin64 x →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000 →
    Fin64 (atanpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x)) ∧
      val (atanpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x)) = Model.roundAt fmt (atanpiR (val x)) :=
  fun _ hx hw => atanpiColdF_spec Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin hx hw

private theorem acc_zero : ∀ x : Binary64, Fin64 x → val x = 0 → atanpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x) = x :=
  fun _ hx h0 => atanpiColdF_zero Mathri.Atan.F64.CR.AccData.D hx h0

/-- `x/π` in front of the accurate path (`Mathri.Atanpi.tnAccF`), for a tiny `x`. -/
def tn (nf : Bool) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 := tnAccIR nf (apCall "atanpi_accurate" body) Γ

theorem tn_ir (nf : Bool) : ArcAccIR (tn nf) (tnAccF nf (atanpiColdF Mathri.Atan.F64.CR.AccData.D)) :=
  tnAccIR_ir nf call_ir

private theorem tn_spec (nf : Bool) : ∀ x : Binary64, Fin64 x →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4350000000000000 →
    Fin64 (tnAccF nf (atanpiColdF Mathri.Atan.F64.CR.AccData.D) (bits64 x)) ∧
      val (tnAccF nf (atanpiColdF Mathri.Atan.F64.CR.AccData.D) (bits64 x)) =
        Model.roundAt fmt (atanpiR (val x)) :=
  fun x hx hw => tnAccF_spec nf tnReal_atanpi (acc_spec x hx hw)

private theorem tn_zero (nf : Bool) : ∀ x : Binary64, Fin64 x → val x = 0 →
    tnAccF nf (atanpiColdF Mathri.Atan.F64.CR.AccData.D) (bits64 x) = x :=
  fun x hx h0 => tnAccF_zero nf hx h0 (acc_zero x hx h0)

/-- `mathri_atanpi_cr` with FMA: the scalar program. -/
def cr : CertifiedAtanpiCR where
  fn := ⟨"mathri_atanpi_cr", atanpi64CRIR true Mathri.Atan.F64.CR.FastData.W
    (apCall "atanpi_accurate" body) (tn false) false⟩
  theorem_ := "Mathri.Atanpi.F64.CR.Gen.cr"
  sound := by
    rw [atanpi64CRIR_run Mathri.Atan.F64.CR.FastData.W call_ir (tn_ir _) _ false]
    exact atanpi64CRF_spec Mathri.Atan.F64.CR.FastData.inst acc_spec (tn_spec _) (tn_zero _)

/-- `mathri_atanpi_cr` with FMA: the program of the SPMD versions. -/
def cr_spmd : CertifiedAtanpiCR where
  fn := ⟨"mathri_atanpi_cr", atanpi64CRIR true Mathri.Atan.F64.CR.FastData.W
    (apCall "atanpi_accurate" body) (tn false) true⟩
  theorem_ := "Mathri.Atanpi.F64.CR.Gen.cr_spmd"
  sound := by
    rw [atanpi64CRIR_run Mathri.Atan.F64.CR.FastData.W call_ir (tn_ir _) _ true]
    exact atanpi64CRF_spec Mathri.Atan.F64.CR.FastData.inst acc_spec (tn_spec _) (tn_zero _)

/-- `mathri_atanpi_cr` without FMA: the scalar program. -/
def crNoFma : CertifiedAtanpiCR where
  fn := ⟨"mathri_atanpi_cr", atanpi64CRIR false Mathri.Atan.F64.CR.FastData.W
    (apCall "atanpi_accurate" body) (tn true) false⟩
  theorem_ := "Mathri.Atanpi.F64.CR.Gen.crNoFma"
  sound := by
    rw [atanpi64CRIR_run Mathri.Atan.F64.CR.FastData.W call_ir (tn_ir _) _ false]
    exact atanpi64CRF_spec Mathri.Atan.F64.CR.FastData.inst acc_spec (tn_spec _) (tn_zero _)

/-- `mathri_atanpi_cr` without FMA: the program of the SPMD versions. -/
def crNoFma_spmd : CertifiedAtanpiCR where
  fn := ⟨"mathri_atanpi_cr", atanpi64CRIR false Mathri.Atan.F64.CR.FastData.W
    (apCall "atanpi_accurate" body) (tn true) true⟩
  theorem_ := "Mathri.Atanpi.F64.CR.Gen.crNoFma_spmd"
  sound := by
    rw [atanpi64CRIR_run Mathri.Atan.F64.CR.FastData.W call_ir (tn_ir _) _ true]
    exact atanpi64CRF_spec Mathri.Atan.F64.CR.FastData.inst acc_spec (tn_spec _) (tn_zero _)

end Mathri.Atanpi.F64.CR.Gen
