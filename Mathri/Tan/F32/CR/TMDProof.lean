/-
The statement of the axiom `Mathri.TMD.tanf_tmd`, proved in the kernel (`tanf_tmd_proved`): a
finite binary32 `x ≥ 2^-12` is a lane of the binade of its exponent field
(`Mathri.Tan.F32.CR.Cert.regions`), or a hard case of `Mathri.TMD.tanfHard`
(`Mathri.Tan.F32.CR.Cert.Hard.hard`), assembled by `Mathri.F32.tanf_of_regions`.

The default build keeps the axiom: the certificates take hours of kernel time. The optional target
`MathriTMD` builds this module and checks it against the axiom.
-/
module

import Mathri.Tan.F32.CR.Cert
public import Mathri.Tan.F32.CR.Cert.Hard

@[expose] public section

namespace Mathri.TMD

open Mathri.F32

/-- **The statement of the axiom `tanf_tmd`, proved**, with no axiom beyond Lean's. -/
theorem tanf_tmd_proved : TanfTMD tanfHard :=
  tanf_of_regions Mathri.Tan.F32.CR.Cert.regions Mathri.Tan.F32.CR.Cert.Hard.hard

end Mathri.TMD
