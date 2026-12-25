/-
`mathri_atanpif_p0`, `mathri_asinpif_p0` and `mathri_acospif_p0` with FMA: the binary64 `atanpi_p27`,
`asinpi_p26` and `acospi_p26` on the binary32 input, rounded (`Mathri.Atanpi.castFn`): faithful, with no
axiom. Outside round-to-nearest they run the `cr` programs (`…_p0_any`).
-/
module

public import Mathri.Atanpi.F32.P0.Cast
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atanpi.F64.P26.AsinGen
public import Mathri.Atanpi.F64.P26.AcosGen
public import Mathri.Atanpi.F64.P27.Gen

@[expose] public section

namespace Mathri.Atanpi.F32.P0.CastInst

open Mathri.Atanpi

def atanpif_p0 : CertifiedAtanpif where
  fn := castFn "mathri_atanpif_p0" "atanpif_p0_core" F64.P27.Gen.p27w.fn
  p := 0
  theorem_ := "Mathri.Atanpi.F32.P0.CastInst.atanpif_p0"
  sound := castFn_atanpi _ _ _ (p := 27) (by decide) F64.P27.Gen.p27w.sound

def asinpif_p0 : CertifiedAsinpif where
  fn := castFn "mathri_asinpif_p0" "asinpif_p0_core" F64.P26.AsinGen.p26.fn
  p := 0
  theorem_ := "Mathri.Atanpi.F32.P0.CastInst.asinpif_p0"
  sound := castFn_asinpi _ _ _ (p := 26) (by decide) F64.P26.AsinGen.p26.sound

def acospif_p0 : CertifiedAcospif where
  fn := castFn "mathri_acospif_p0" "acospif_p0_core" F64.P26.AcosGen.p26.fn
  p := 0
  theorem_ := "Mathri.Atanpi.F32.P0.CastInst.acospif_p0"
  sound := castFn_acospi _ _ _ (p := 26) (by decide) F64.P26.AcosGen.p26.sound

/-- With the `cr` programs outside round-to-nearest they keep their promise in every mode. -/
theorem atanpif_p0_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p0.fn.runAlt atanpifCrFma.fn m) 0 :=
  atanpif_alt atanpif_p0 atanpifCrFma atanpifCrFma_any (by decide) m

theorem asinpif_p0_any (m : Mathri.IR.Mode) :
    AsinpiSpec32 (asinpif_p0.fn.runAlt asinpifCrFma.fn m) 0 :=
  asinpif_alt asinpif_p0 asinpifCrFma asinpifCrFma_any (by decide) m

theorem acospif_p0_any (m : Mathri.IR.Mode) :
    AcospiSpec32 (acospif_p0.fn.runAlt acospifCrFma.fn m) 0 :=
  acospif_alt acospif_p0 acospifCrFma acospifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P0.CastInst
