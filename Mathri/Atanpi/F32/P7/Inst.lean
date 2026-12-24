/-
`mathri_asinpif_p7` and `mathri_acospif_p7`: binary32 `asinpi` and `acospi` within `2^7` ulp on
every input, in binary32 arithmetic with FMA: the kernels of `mathri_asinf_p6` and
`mathri_acosf_p6` (`Mathri.Atan.F32.P6.Fn`) times `RN(1/π)` (`Mathri.Atanpi.Pn.asinpifGK_spec`:
`2^6·1.2734 + 1.688 ≤ 2^7`), with no axiom. Outside round-to-nearest they run the `cr` programs,
faithful in every mode (`…_p7_any`).
-/
module

public import Mathri.Atanpi.F32.TierShell
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atan.F32.P6.Inst

@[expose] public section

namespace Mathri.Atanpi.F32.P7.Inst

open Mathri.Atanpi Mathri.Atanpi.Pn Mathri.Atan Mathri.Atan.Pn Mathri.Atan.F32.P6
  FloatLib.Floats

theorem asinpif_hone :
    Mathri.Atan.P6.asinK 0x3f800000#32 * cInvPi = ExecFloat.Binary.ofNatBits 0x3f000000 := by
  decide +kernel

theorem asinpif_spec : AsinpiSpec32 (asinpifGK Mathri.Atan.P6.asinK) 7 :=
  asinpifGK_spec (N := 6) (M := 7) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hx h1 h12 =>
      asinK_spec Approx.approx Mathri.Atan.P6.asin_lo Mathri.Atan.P6.asin_hi PcsA.asinLo_ok
        PcsB.asinHi_ok hx h1 h12) asinpif_hone

theorem acospif_spec : AcospiSpec32 (acospifGK Mathri.Atan.P6.acosK) 7 :=
  acospifGK_spec (N := 6) (M := 7) (by norm_num) (by norm_num) (by norm_num) fun _ hx h1 =>
    acosK_spec Approx.approx Mathri.Atan.P6.acos_one Mathri.Atan.P6.acos_lp Mathri.Atan.P6.acos_ln
      Mathri.Atan.P6.acos_hp Mathri.Atan.P6.acos_hn PcsA.acosLoPos_ok PcsA.acosLoNeg_ok
      PcsB.acosHiPos_ok PcsB.acosHiNeg_ok hx h1

def asinpif_p7 : CertifiedAsinpif where
  fn := asinpifFn "mathri_asinpif_p7" Mathri.Atan.P6.asinKIR
  p := 7
  theorem_ := "Mathri.Atanpi.F32.P7.Inst.asinpif_p7"
  sound := by
    rw [show (asinpifFn _ Mathri.Atan.P6.asinKIR).run = asinpifGK Mathri.Atan.P6.asinK from
      funext (asinpifFn_run (fun _ _ _ => rfl) _)]
    exact asinpif_spec

def acospif_p7 : CertifiedAcospif where
  fn := acospifFn "mathri_acospif_p7" Mathri.Atan.P6.acosKIR
  p := 7
  theorem_ := "Mathri.Atanpi.F32.P7.Inst.acospif_p7"
  sound := by
    rw [show (acospifFn _ Mathri.Atan.P6.acosKIR).run = acospifGK Mathri.Atan.P6.acosK from
      funext (acospifFn_run (fun _ _ => rfl) _)]
    exact acospif_spec

theorem asinpif_p7_any (m : Mathri.IR.Mode) :
    AsinpiSpec32 (asinpif_p7.fn.runAlt asinpifCrFma.fn m) 7 :=
  asinpif_alt asinpif_p7 asinpifCrFma asinpifCrFma_any (by decide) m

theorem acospif_p7_any (m : Mathri.IR.Mode) :
    AcospiSpec32 (acospif_p7.fn.runAlt acospifCrFma.fn m) 7 :=
  acospif_alt acospif_p7 acospifCrFma acospifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P7.Inst
