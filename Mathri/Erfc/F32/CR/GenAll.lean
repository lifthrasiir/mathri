/-
`mathri_erfcf_cr_all`: the program of `Mathri.Erfc.F32.CR.GenFma`, for tests and measurements. `mathri_erfcf_cr`
with FMA (`Mathri.Erfc.F32.CR.Estrin.Gen`) runs it outside its cells and outside round-to-nearest.
-/
module

public import Mathri.Erfc.F32.CR.GenFma
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F32.CR.GenAll

/-- The certified function. -/
def cr : Mathri.Erfc.CertifiedErfcfCR where
  fn := ⟨"mathri_erfcf_cr_all", GenFma.fn.body⟩
  theorem_ := "Mathri.Erfc.F32.CR.GenAll.cr"
  sound := GenFma.cr.sound

end Mathri.Erfc.F32.CR.GenAll
