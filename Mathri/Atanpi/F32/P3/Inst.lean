/-
`mathri_atanpif_p3`: binary32 `atanpi` within `2^3` ulp on every input, in binary32 arithmetic with FMA:
the kernel of `mathri_atanf_p1` (`Mathri.Atan.F32.P1`, `2^1` ulp) times `RN(1/π)`
(`Mathri.Atanpi.Pn.atanpifGK_spec`: `2·1.2734 + 1.688 ≤ 2^3`), with no axiom. For SPMD code. Outside
round-to-nearest it runs `cr`, faithful in every mode (`atanpif_p3_any`).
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

def atanpif_p3 : CertifiedAtanpif where
  fn := atanpifFn "mathri_atanpif_p3" P1.atanKIR
  p := 3
  theorem_ := "Mathri.Atanpi.F32.P3.Inst.atanpif_p3"
  sound := by
    rw [show (atanpifFn _ P1.atanKIR).run = atanpifGK P1.atanK from
      funext (atanpifFn_run (fun _ _ _ => rfl) _)]
    exact atanpif_spec

/-- With `cr` outside round-to-nearest it keeps its promise in every mode. -/
theorem atanpif_p3_any (m : Mathri.IR.Mode) :
    AtanpiSpec32 (atanpif_p3.fn.runAlt atanpifCrFma.fn m) 3 :=
  atanpif_alt atanpif_p3 atanpifCrFma atanpifCrFma_any (by decide) m

end Mathri.Atanpi.F32.P3.Inst
