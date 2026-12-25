/-
`mathri_asecf_in` (docs/asec.md): the strict enclosure, on the kernel, the exceptions and the axiom of
`mathri_asecf_cr`, which takes its directed modes from it. No FMA.
-/
module

public import Mathri.Special.Asec.F32.Fn
public import Mathri.Special.Asec.F32.CR.Data
public import Mathri.Special.Asec.F32.CR.TMD
public import Mathri.Special.Asec.F64.P0.Gen
import Mathri.Special.Asec.F32.CR.Spec
import Mathri.Special.Asec.F32.Cell

@[expose] public section

namespace Mathri.Special.Asec.F32.IN.Gen

open Mathri.Special.Asec.F32.CR.Data

set_option maxRecDepth 100000 in
/-- `mathri_asecf_in`. -/
def certified : CertifiedAsecfIn where
  fn := ⟨"mathri_asecf_in", asecInIR asecX asecH (kerIR32 "asecf_asec" F64.P0.Gen.certified.fn.body)⟩
  theorem_ := "Mathri.Special.Asec.F32.IN.Gen.certified"
  sound := by
    rw [funext (asecIn_run (by decide +kernel : Mathri.CellPoly.cpHashOK asecH asecX = true) _)]
    exact asecIn_spec ⟨by decide +kernel, by decide +kernel⟩ Mathri.TMD.asecf_cell
      F64.P0.Gen.certified.sound

end Mathri.Special.Asec.F32.IN.Gen
