/-
The FMA-free `mathri_asinpif_p0` and `mathri_acospif_p0`: the FMA-free binary64 `asinpi_p27` and `acospi_p27` on
the binary32 input, rounded (`Mathri.Atanpi.castFn`): faithful, with no axiom. The scalar ones take a branch
for a tiny `x` (`Mathri.Atanpi.tinyFn`), which the SPMD ones (`…V`) do without. Outside round-to-nearest they run
the `cr` programs (`…_any`).
-/
module

public import Mathri.Atanpi.F32.CastTiny
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atanpi.F32.P0.Cast
public import Mathri.Atanpi.F64.P27.AsinGen
public import Mathri.Atanpi.F64.P27.AcosGen

@[expose] public section

namespace Mathri.Atanpi.F32.P0.NoFma

open Mathri.IR Mathri.Atanpi

/-- `asinpi_p27` with the arm for a tiny `x`. -/
def asinCore : Fn1D :=
  tinyFn 0x3f30000000000000#64 asinTinyIR "asinpif_p0_nf_poly" F64.P27.AsinGen.p27NoFma.fn "asinpif_p0_nf_core"

/-- `acospi_p27` with the arm for a tiny `x`. -/
def acosCore : Fn1D :=
  tinyFn 0x3f30000000000000#64 acosTinyIR "acospif_p0_nf_poly" F64.P27.AcosGen.p27NoFma.fn "acospif_p0_nf_core"

theorem asinCore_spec : AsinpiSpec64 asinCore.run 27 := by
  rw [asinCore, tinyFn_run (tm := asinTiny) (fun _ _ => rfl)]
  exact asinTiny_spec F64.P27.AsinGen.p27NoFma.sound

theorem acosCore_spec : AcospiSpec64 acosCore.run 27 := by
  rw [acosCore, tinyFn_run (tm := acosTiny) (fun _ _ => rfl)]
  exact acosTiny_spec F64.P27.AcosGen.p27NoFma.sound

def asinpif_p0 : CertifiedAsinpif where
  fn := castFn "mathri_asinpif_p0" "asinpif_p0_nf_core" asinCore
  p := 0
  theorem_ := "Mathri.Atanpi.F32.P0.NoFma.asinpif_p0"
  sound := castFn_asinpi _ _ _ (p := 27) (by decide) asinCore_spec

def asinpif_p0V : CertifiedAsinpif where
  fn := castFn "mathri_asinpif_p0_v" "asinpif_p0_nf_coreV" F64.P27.AsinGen.p27NoFma.fn
  p := 0
  theorem_ := "Mathri.Atanpi.F32.P0.NoFma.asinpif_p0V"
  sound := castFn_asinpi _ _ _ (p := 27) (by decide) F64.P27.AsinGen.p27NoFma.sound

def acospif_p0 : CertifiedAcospif where
  fn := castFn "mathri_acospif_p0" "acospif_p0_nf_core" acosCore
  p := 0
  theorem_ := "Mathri.Atanpi.F32.P0.NoFma.acospif_p0"
  sound := castFn_acospi _ _ _ (p := 27) (by decide) acosCore_spec

def acospif_p0V : CertifiedAcospif where
  fn := castFn "mathri_acospif_p0_v" "acospif_p0_nf_coreV" F64.P27.AcosGen.p27NoFma.fn
  p := 0
  theorem_ := "Mathri.Atanpi.F32.P0.NoFma.acospif_p0V"
  sound := castFn_acospi _ _ _ (p := 27) (by decide) F64.P27.AcosGen.p27NoFma.sound

/-- With the `cr` programs outside round-to-nearest they keep their promise in every mode. -/
theorem asinpif_p0_any (m : Mathri.IR.Mode) : AsinpiSpec32 (asinpif_p0.fn.runAlt asinpifCr.fn m) 0 :=
  asinpif_alt asinpif_p0 asinpifCr asinpifCr_any (by decide) m

theorem asinpif_p0V_any (m : Mathri.IR.Mode) : AsinpiSpec32 (asinpif_p0V.fn.runAlt asinpifCr.fn m) 0 :=
  asinpif_alt asinpif_p0V asinpifCr asinpifCr_any (by decide) m

theorem acospif_p0_any (m : Mathri.IR.Mode) : AcospiSpec32 (acospif_p0.fn.runAlt acospifCr.fn m) 0 :=
  acospif_alt acospif_p0 acospifCr acospifCr_any (by decide) m

theorem acospif_p0V_any (m : Mathri.IR.Mode) : AcospiSpec32 (acospif_p0V.fn.runAlt acospifCr.fn m) 0 :=
  acospif_alt acospif_p0V acospifCr acospifCr_any (by decide) m

end Mathri.Atanpi.F32.P0.NoFma
