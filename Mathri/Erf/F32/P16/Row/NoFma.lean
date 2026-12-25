/-
`mathri_erff_p16` without FMA (docs/erff.md): the rows and the scheme of `Mathri.Erf.F32.P16.Row.Gen`, each step a
product and a sum, by the same checks. Within `2^16` ulp of `erf x` in round-to-nearest, with no axiom. In the other
modes it runs `mathri_erff_cr` without FMA, within one ulp in every mode (`p16_any`).
-/
module

public import Mathri.Erf.F32.P16.Row.Gen

@[expose] public section

namespace Mathri.Erf.F32.P16.Row.NoFma

open Mathri.Erf Mathri.Erf.F32.Row

/-- `mathri_erff_p16` without FMA, `2^16` ulp in round-to-nearest. -/
def p16 : CertifiedErff where
  fn := erffLinFn false Data.T "mathri_erff_p16"
  p := 16
  theorem_ := "Mathri.Erf.F32.P16.Row.NoFma.p16"
  sound := by
    rw [show (erffLinFn false Data.T "mathri_erff_p16").run = _ from
      funext (erffLinFn_run false Data.T _)]
    exact erffRow_spec (Gen.ok false)

/-- `p16`, with `mathri_erff_cr` outside round-to-nearest, keeps its promise in every mode. -/
theorem p16_any (m : Mathri.IR.Mode) :
    ErfSpec32 (p16.fn.runAlt Mathri.Erf.F32.CR.Any.certified0.fn m) 16 :=
  erff_alt p16 Mathri.Erf.F32.CR.Any.certified0 Mathri.Erf.F32.CR.Any.any (by decide) m

end Mathri.Erf.F32.P16.Row.NoFma
