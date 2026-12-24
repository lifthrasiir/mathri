/-
`mathri_atanpif_p5`: binary32 `atanpi` within `2^5` ulp on every input, in binary32 arithmetic with
FMA: the kernel of `mathri_atanf_p4` (`Mathri.Atan.F32.P4.Fn`) times `RN(1/π)`
(`Mathri.Atanpi.Pn.atanpifGK_spec`: `2^4·1.2734 + 1.688 ≤ 2^5`), with no axiom. Outside
round-to-nearest it runs `mathri_atanpif_cr`, faithful in every mode (`atanpif_p5_any`).
-/
module

public import Mathri.Atanpi.F32.TierShell
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atan.F32.P4.Inst

@[expose] public section

namespace Mathri.Atanpi.F32.P5.Inst

open Mathri.Atanpi Mathri.Atanpi.Pn Mathri.Atan Mathri.Atan.Pn Mathri.Atan.F32.P4

theorem atanpif_spec : AtanpiSpec32 (atanpifGK Mathri.Atan.P4.atanK) 5 :=
  atanpifGK_spec (N := 4) (M := 5) (by norm_num) (by norm_num) (by norm_num) fun _ hx h12 =>
    atanK_spec Approx.approx Mathri.Atan.P4.atan_lo Mathri.Atan.P4.atan_hi Pcs.atanLo_ok
      Pcs.atanHi_ok hx h12

def atanpif_p5 : CertifiedAtanpif where
  fn := atanpifFn "mathri_atanpif_p5" Mathri.Atan.P4.atanKIR
  p := 5
  theorem_ := "Mathri.Atanpi.F32.P5.Inst.atanpif_p5"
  sound := by
    rw [show (atanpifFn _ Mathri.Atan.P4.atanKIR).run = atanpifGK Mathri.Atan.P4.atanK from
      funext (atanpifFn_run (fun _ _ _ => rfl) _)]
    exact atanpif_spec

/-- `atanpif_p5`, with `mathri_atanpif_cr` outside round-to-nearest, keeps its promise in every
mode. -/
theorem atanpif_p5_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p5.fn.runAlt atanpifCrFma.fn m) 5 :=
  atanpif_alt atanpif_p5 atanpifCrFma atanpifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P5.Inst
