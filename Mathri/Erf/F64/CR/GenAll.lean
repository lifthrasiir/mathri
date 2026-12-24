/-
`mathri_erf_cr_all`: the program of `Mathri.Erf.F64.CR.GenFma`, for tests and measurements. `mathri_erf_cr`
with FMA (`Mathri.Erf.F64.CR.Row.Gen`) runs it where its first stage gives no result and outside
round-to-nearest.
-/
module

public import Mathri.Erf.F64.CR.GenFma
public import Mathri.Erf.Promise

@[expose] public section

namespace Mathri.Erf.F64.CR.GenAll

/-- The certified function. -/
def cr : Mathri.Erf.CertifiedErfCR where
  fn := ⟨"mathri_erf_cr_all", GenFma.fn.body⟩
  theorem_ := "Mathri.Erf.F64.CR.GenAll.cr"
  sound := GenFma.cr.sound
  noFail := GenFma.cr.noFail

end Mathri.Erf.F64.CR.GenAll
