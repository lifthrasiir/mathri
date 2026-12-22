/-
`mathri_tgammaf_cr` with FMA: the same program as `Mathri.Tgamma.F32.CR.Gen`, with the kernel's
Horner scheme one `fma` per step (`Mathri.Exp10m1.hornerFM`), within the same error bound
(`hornerFM_err`), so the certificates, the exceptions and the axiom are those of `Gen`.
-/
module

public import Mathri.Tgamma.F32.CR.Gen

@[expose] public section

namespace Mathri.Tgamma.F32.CR.GenFma

open Mathri.Tgamma Mathri.Tgamma.F32.Data Mathri.Tgamma.F32.CR.Exc

/-- The words of `Data.words`, with an FMA Horner scheme. -/
def wordsF : TgWords := { words with fma := true }

theorem ok : TgCROK wordsF P E glit X Mathri.TMD.tgammafCellNear :=
  ⟨⟨F32.Cert.polyOK.dec, F32.Cert.polyOK.small, F32.Cert.polyOK.ne, F32.Cert.polyOK.approx,
    F32.Cert.polyOK.ep_ge, F32.Cert.polyOK.err, F32.Cert.polyOK.bnd⟩, F32.Cert.tinyOK, F32.Cert.endsOK,
    CR.Gen.cover, CR.Gen.excOK⟩

/-- `mathri_tgammaf_cr` with FMA. -/
def fn : Mathri.IR.Fn1 := tgCRFn wordsF X H "mathri_tgammaf_cr"

/-- **`mathri_tgammaf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.tgammaf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : TgammaSpec32RM m (fn.runM m) :=
  tgCRFn_spec ok Mathri.TMD.tgammaf_cell CR.Gen.hashOK _ m

/-- `mathri_tgammaf_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedTgammafCR where
  fn := fn
  theorem_ := "Mathri.Tgamma.F32.CR.GenFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ spec .nearest

end Mathri.Tgamma.F32.CR.GenFma
