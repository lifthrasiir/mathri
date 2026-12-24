/-
`mathri_atanpif_p3`, `mathri_asinpif_p3` and `mathri_acospif_p3`: binary32 `atanpi`, `asinpi` and
`acospi` within `2^3` ulp on every input, in binary32 arithmetic with FMA: the kernels of
`mathri_atanf_p1`, `mathri_asinf_p1` and `mathri_acosf_p1` (`Mathri.Atan.F32.P1`, `2^1` ulp) times
`RN(1/π)` (`Mathri.Atanpi.Pn.atanpifGK_spec`: `2·1.2734 + 1.688 ≤ 2^3`), with no axiom. Outside
round-to-nearest they run the `cr` programs, faithful in every mode (`…_p3_any`).
-/
module

public import Mathri.Atanpi.F32.TierShell
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atan.F32.P1.Inst

@[expose] public section

namespace Mathri.Atanpi.F32.P3.Inst

open Mathri.Atanpi Mathri.Atanpi.Pn Mathri.Atan Mathri.Atan.P1 FloatLib.Floats

theorem atanpif_spec : AtanpiSpec32 (atanpifGK P1.atanK) 3 :=
  atanpifGK_spec (N := 1) (M := 3) (by norm_num) (by norm_num) (by norm_num) fun _ hx h12 =>
    atanK_spec hx h12

theorem asinpif_hone : P1.asinK 0x3f800000#32 * cInvPi = ExecFloat.Binary.ofNatBits 0x3f000000 := by
  decide +kernel

theorem asinpif_spec : AsinpiSpec32 (asinpifGK P1.asinK) 3 :=
  asinpifGK_spec (N := 1) (M := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hx h1 h12 => asinK_spec hx h1 h12) asinpif_hone

theorem acospif_spec : AcospiSpec32 (acospifGK P1.acosK) 3 :=
  acospifGK_spec (N := 1) (M := 3) (by norm_num) (by norm_num) (by norm_num)
    fun _ hx h1 => acosK_spec hx h1

def atanpif_p3 : CertifiedAtanpif where
  fn := atanpifFn "mathri_atanpif_p3" P1.atanKIR
  p := 3
  theorem_ := "Mathri.Atanpi.F32.P3.Inst.atanpif_p3"
  sound := by
    rw [show (atanpifFn _ P1.atanKIR).run = atanpifGK P1.atanK from
      funext (atanpifFn_run (fun _ _ _ => rfl) _)]
    exact atanpif_spec

def asinpif_p3 : CertifiedAsinpif where
  fn := asinpifFn "mathri_asinpif_p3" P1.asinKIR
  p := 3
  theorem_ := "Mathri.Atanpi.F32.P3.Inst.asinpif_p3"
  sound := by
    rw [show (asinpifFn _ P1.asinKIR).run = asinpifGK P1.asinK from
      funext (asinpifFn_run (fun _ _ _ => rfl) _)]
    exact asinpif_spec

def acospif_p3 : CertifiedAcospif where
  fn := acospifFn "mathri_acospif_p3" P1.acosKIR
  p := 3
  theorem_ := "Mathri.Atanpi.F32.P3.Inst.acospif_p3"
  sound := by
    rw [show (acospifFn _ P1.acosKIR).run = acospifGK P1.acosK from
      funext (acospifFn_run (fun _ _ => rfl) _)]
    exact acospif_spec

/-- The tiers, with the `cr` programs outside round-to-nearest, keep their promise in every mode. -/
theorem atanpif_p3_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p3.fn.runAlt atanpifCrFma.fn m) 3 :=
  atanpif_alt atanpif_p3 atanpifCrFma atanpifCrFma_any (by decide) m

theorem asinpif_p3_any (m : Mathri.IR.Mode) :
    AsinpiSpec32 (asinpif_p3.fn.runAlt asinpifCrFma.fn m) 3 :=
  asinpif_alt asinpif_p3 asinpifCrFma asinpifCrFma_any (by decide) m

theorem acospif_p3_any (m : Mathri.IR.Mode) :
    AcospiSpec32 (acospif_p3.fn.runAlt acospifCrFma.fn m) 3 :=
  acospif_alt acospif_p3 acospifCrFma acospifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P3.Inst
