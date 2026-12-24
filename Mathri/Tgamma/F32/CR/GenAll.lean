/-
`mathri_tgammaf_cr_all`: the program of `Mathri.Tgamma.F32.CR.GenFma`, for tests and measurements. `mathri_tgammaf_cr`
with FMA (`Mathri.Tgamma.F32.CR.Estrin.Gen`) runs it outside its cells and outside round-to-nearest.
-/
module

public import Mathri.Tgamma.F32.CR.GenFma
public import Mathri.Tgamma.Promise

@[expose] public section

namespace Mathri.Tgamma.F32.CR.GenAll

/-- The certified function. -/
def cr : Mathri.Tgamma.CertifiedTgammafCR where
  fn := ⟨"mathri_tgammaf_cr_all", GenFma.fn.body⟩
  theorem_ := "Mathri.Tgamma.F32.CR.GenAll.cr"
  sound := GenFma.cr.sound

end Mathri.Tgamma.F32.CR.GenAll
