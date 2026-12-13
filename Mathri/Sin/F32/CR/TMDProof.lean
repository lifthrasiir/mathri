/-
The statement of the axiom `Mathri.TMD.sinf_tmd`, proved in the kernel (`sinf_tmd_proved`): a
finite binary32 `x ≥ 2^-12` is a lane of the binade of its exponent field
(`Mathri.Sin.F32.CR.Cert.regions`), or a hard case of `Mathri.TMD.sinfHard`
(`Mathri.Sin.F32.CR.Cert.Hard.hard`), assembled by `Mathri.F32.tmd_of_regions`.

The default build keeps the axiom: the certificates take more than an hour of kernel time. The
optional target `MathriTMD` builds this module and checks it against the axiom.
-/
module

import Mathri.Sin.F32.CR.Cert
import Mathri.F32.SinTMD
public import Mathri.Sin.F32.CR.Cert.Hard

@[expose] public section

namespace Mathri.TMD

open Mathri.F32

/-- **The statement of the axiom `sinf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem sinf_tmd_proved : SinfTMD sinfHard :=
  tmd_of_regions (cos := false) (f := Real.sin) (fun _ => rfl)
    Mathri.Sin.F32.CR.Cert.regions Mathri.Sin.F32.CR.Cert.Hard.hard

end Mathri.TMD
