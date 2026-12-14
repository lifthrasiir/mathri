/-
The statement of the axiom `Mathri.TMD.cosf_tmd`, proved in the kernel (`cosf_tmd_proved`): a
finite binary32 `x ≥ 2^-12` is a lane of the binade of its exponent field
(`Mathri.Cos.F32.CR.Cert.regions`), or a hard case of `Mathri.TMD.cosfHard`
(`Mathri.Cos.F32.CR.Cert.Hard.hard`), assembled by `Mathri.F32.tmd_of_regions`.

The default build keeps the axiom: the certificates take more than an hour of kernel time. The
optional target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Cos.F32.CR.Cert
import Mathri.F32.SinTMD
import Mathri.Cos.F32.CR.Cert.Hard

@[expose] public section

namespace Mathri.TMD

open Mathri.F32

/-- **The statement of the axiom `cosf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem cosf_tmd_proved : CosfTMD cosfHard :=
  tmd_of_regions (cos := true) (f := Real.cos) (fun _ => rfl)
    Mathri.Cos.F32.CR.Cert.regions Mathri.Cos.F32.CR.Cert.Hard.hard

end Mathri.TMD
