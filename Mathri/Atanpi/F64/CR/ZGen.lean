/-
The correctly rounded binary64 `atanpi` with FMA in two stages: `mathri_atanpi_cr`, the first stage
`Mathri.Atanpi.ap64KZ` with its test after the result, the accurate path of `Mathri.Atanpi.F64.CR.Gen`
(axiom `Mathri.TMD.atanpi_tmd`) when the test fails, and the program there outside
`2^-27 ≤ |x| < 255`. Scalar: the SPMD versions run `Gen.cr_spmd`.
-/
module

public import Mathri.Atanpi.F64.CR.Gen
public import Mathri.Atanpi.F64.CR.ZSpec

@[expose] public section

namespace Mathri.Atanpi.F64.CR.ZGen

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64

/-- The program outside the first stage's range. -/
def rest : Exp [.f64] .f64 :=
  atanpi64CRIR true Mathri.Atan.F64.CR.FastData.W (apCall "atanpi_accurate" Gen.body) (Gen.tn false) false

/-- `mathri_atanpi_cr` with FMA, in two stages. -/
def cr : CertifiedAtanpiCR where
  fn := ⟨"mathri_atanpi_cr", atanpi64ZIR (apCall "atanpi_accurate" Gen.body) rest⟩
  theorem_ := "Mathri.Atanpi.F64.CR.ZGen.cr"
  sound := by
    rw [atanpi64ZIR_run Gen.call_ir rest _]
    exact atanpi64ZF_spec Gen.cr.sound Gen.acc_spec

end Mathri.Atanpi.F64.CR.ZGen
