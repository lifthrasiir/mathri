/-
`mathri_acospi_in`, with FMA and without: `Mathri.Atanpi.acospi64InIR` around the cold call of the
truncating accurate path `acospi_accurate_in` (`Mathri.Atanpi.acospiColdIR` with `z`), which
encloses `acospi x` on `2^-55 ≤ |x| < 1` (`acc_spec`: `Mathri.Atanpi.acospiAccIn_spec`, under the
axiom `Mathri.TMD.acospi_in_tmd`).
-/
module

public import Mathri.Atanpi.F64.IN.AcosSpec
public import Mathri.Atan.F64.CR.AccData
import Mathri.Atan.F64.CR.Inst
import Mathri.Atanpi.F64.AccSpecSin
import Mathri.Atanpi.F64.CR.Spec
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi.F64.IN.AcosGen

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- The cold truncating accurate path, built once and shared by both programs. -/
def body : Exp [.u64] .f64 := acospiColdIR Mathri.Atan.F64.CR.AccData.D true

private theorem call_ir :
    ArcAccIR (apCall "acospi_accurate_in" body) (acospiColdF Mathri.Atan.F64.CR.AccData.D · true) :=
  apCall_ir' _ _

private theorem acc_spec : AcospiInAccSpec (acospiColdF Mathri.Atan.F64.CR.AccData.D · true) := by
  intro x hx hlo hhi
  beta_reduce
  obtain ⟨hP, f, e⟩ := acospiAccIn_spec Mathri.Atan.F64.CR.AccData.inst hx hlo hhi
  rw [acospiColdF_acc Mathri.Atan.F64.CR.Inst.lin (by rw [sp64_bits]; exact hP) true, sp64_bits]
  have hlt : acospiAccG true Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 :=
    accG_lt hP.2.2 (mulIP_lt hP.2.1) _ true
  rw [toNatBits_ofNatBits64 _ hlt]
  exact ⟨f, e⟩

/-- `mathri_acospi_in` with FMA. -/
def acospi_in : CertifiedAcospiIn where
  fn := acospi64InFn true (apCall "acospi_accurate_in" body) "mathri_acospi_in"
  theorem_ := "Mathri.Atanpi.F64.IN.AcosGen.acospi_in"
  sound := by exact acospi64InFn_spec call_ir acc_spec _

/-- `mathri_acospi_in` without FMA. -/
def acospi_inNoFma : CertifiedAcospiIn where
  fn := acospi64InFn false (apCall "acospi_accurate_in" body) "mathri_acospi_in"
  theorem_ := "Mathri.Atanpi.F64.IN.AcosGen.acospi_inNoFma"
  sound := by exact acospi64InFn_spec call_ir acc_spec _

end Mathri.Atanpi.F64.IN.AcosGen
