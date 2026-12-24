/-
`mathri_erfc_cr_all`: the program of `Mathri.Erfc.F64.CR.GenFma`, for tests and measurements. `mathri_erfc_cr`
with FMA (`Mathri.Erfc.F64.CR.Row.Gen`) runs it where its first stage gives no result and outside
round-to-nearest.
-/
module

public import Mathri.Erfc.F64.CR.GenFma
public import Mathri.Erfc.Promise

@[expose] public section

namespace Mathri.Erfc.F64.CR.GenAll

/-- The certified function. -/
def cr : Mathri.Erfc.CertifiedErfcCR where
  fn := ⟨"mathri_erfc_cr_all", GenFma.fn.body⟩
  theorem_ := "Mathri.Erfc.F64.CR.GenAll.cr"
  sound := GenFma.cr.sound
  noFail := GenFma.cr.noFail

end Mathri.Erfc.F64.CR.GenAll
