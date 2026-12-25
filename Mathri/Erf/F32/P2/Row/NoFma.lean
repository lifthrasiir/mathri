/-
`mathri_erff_p2` without FMA (docs/erff.md): the rows and the scheme of `Mathri.Erf.F32.P2.Row.Gen`, each step a
product and a sum, by the same checks. Within `2^2` ulp of `erf x` in round-to-nearest, with no axiom. In the other
modes it runs `mathri_erff_cr` without FMA, within one ulp in every mode (`p2_any`).
-/
module

public import Mathri.Erf.F32.P2.Row.Gen

@[expose] public section

namespace Mathri.Erf.F32.P2.Row.NoFma

open Mathri.Erf Mathri.Erf.F32.Row

/-- `mathri_erff_p2` without FMA, `2^2` ulp in round-to-nearest. -/
def p2 : CertifiedErff where
  fn := erffCubFn false Data.T "mathri_erff_p2"
  p := 2
  theorem_ := "Mathri.Erf.F32.P2.Row.NoFma.p2"
  sound := by
    rw [show (erffCubFn false Data.T "mathri_erff_p2").run = _ from
      funext (erffCubFn_run false Data.T _)]
    exact erffRow_spec (Gen.ok false)

/-- `p2`, with `mathri_erff_cr` outside round-to-nearest, keeps its promise in every mode. -/
theorem p2_any (m : Mathri.IR.Mode) :
    ErfSpec32 (p2.fn.runAlt Mathri.Erf.F32.CR.Any.certified0.fn m) 2 :=
  erff_alt p2 Mathri.Erf.F32.CR.Any.certified0 Mathri.Erf.F32.CR.Any.any (by decide) m

end Mathri.Erf.F32.P2.Row.NoFma
