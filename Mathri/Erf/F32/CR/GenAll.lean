/-
`mathri_erff_cr_all`: the program of `Mathri.Erf.F32.CR.GenFma`, for tests and measurements. `mathri_erff_cr`
with FMA (`Mathri.Erf.F32.CR.Estrin.Gen`) runs it outside its cells and outside round-to-nearest.
-/
module

public import Mathri.Erf.F32.CR.GenFma
public import Mathri.Erf.Promise

@[expose] public section

namespace Mathri.Erf.F32.CR.GenAll

/-- The certified function. -/
def cr : Mathri.Erf.CertifiedErffCR where
  fn := ⟨"mathri_erff_cr_all", GenFma.fn.body⟩
  theorem_ := "Mathri.Erf.F32.CR.GenAll.cr"
  sound := GenFma.cr.sound

end Mathri.Erf.F32.CR.GenAll
