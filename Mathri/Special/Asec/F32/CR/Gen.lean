/-
`mathri_asecf_cr` (docs/asec.md): correctly rounded under `Mathri.TMD.asecf_cell`, on the binary64
`asec_p0`. No FMA: it serves both ladders.
-/
module

public import Mathri.Special.Asec.F32.Fn
public import Mathri.Special.Asec.F32.CR.Data
public import Mathri.Special.Asec.F32.CR.TMD
public import Mathri.Special.Asec.F64.P0.Gen
import Mathri.Special.Asec.F32.CR.Spec
import Mathri.Special.Asec.F32.Cell

@[expose] public section

namespace Mathri.Special.Asec.F32.CR.Gen

open Mathri.Special.Asec.F32.CR.Data

set_option maxRecDepth 100000 in
/-- `mathri_asecf_cr`. -/
def certified : CertifiedAsecfCR where
  fn := ⟨"mathri_asecf_cr", asecCRIR asecX asecH (kerIR32 "asecf_asec" F64.P0.Gen.certified.fn.body)⟩
  theorem_ := "Mathri.Special.Asec.F32.CR.Gen.certified"
  sound := by
    rw [funext (asecCR_run (by decide +kernel : Mathri.CellPoly.cpHashOK asecH asecX = true) _)]
    exact asecCR_spec ⟨by decide +kernel, by decide +kernel⟩ Mathri.TMD.asecf_cell
      F64.P0.Gen.certified.sound

end Mathri.Special.Asec.F32.CR.Gen
