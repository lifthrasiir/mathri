/-
`mathri_atanpif_p14`: binary32 `atanpi` within `2^14` ulp on every input, in binary32 arithmetic
with FMA: the kernel of `mathri_atanf_p13` (`Mathri.Atan.F32.P13.Fn`) times `RN(1/π)`
(`Mathri.Atanpi.Pn.atanpifGK_spec`: `2^13·1.2734 + 1.688 ≤ 2^14`), with no axiom. Outside
round-to-nearest it runs `mathri_atanpif_cr`, faithful in every mode (`atanpif_p14_any`).
-/
module

public import Mathri.Atanpi.F32.TierShell
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atan.F32.P13.Inst

@[expose] public section

namespace Mathri.Atanpi.F32.P14.Inst

open Mathri.Atanpi Mathri.Atanpi.Pn Mathri.Atan Mathri.Atan.Pn Mathri.Atan.F32.P13

theorem atanpif_spec : AtanpiSpec32 (atanpifGK Mathri.Atan.P13.atanK) 14 :=
  atanpifGK_spec (N := 13) (M := 14) (by norm_num) (by norm_num) (by norm_num) fun _ hx h12 =>
    atanK_spec Approx.approx Mathri.Atan.P13.atan_lo Mathri.Atan.P13.atan_hi Pcs.atanLo_ok
      Pcs.atanHi_ok hx h12

def atanpif_p14 : CertifiedAtanpif where
  fn := atanpifFn "mathri_atanpif_p14" Mathri.Atan.P13.atanKIR
  p := 14
  theorem_ := "Mathri.Atanpi.F32.P14.Inst.atanpif_p14"
  sound := by
    rw [show (atanpifFn _ Mathri.Atan.P13.atanKIR).run = atanpifGK Mathri.Atan.P13.atanK from
      funext (atanpifFn_run (fun _ _ _ => rfl) _)]
    exact atanpif_spec

/-- `atanpif_p14`, with `mathri_atanpif_cr` outside round-to-nearest, keeps its promise in every
mode. -/
theorem atanpif_p14_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p14.fn.runAlt atanpifCrFma.fn m) 14 :=
  atanpif_alt atanpif_p14 atanpifCrFma atanpifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P14.Inst
