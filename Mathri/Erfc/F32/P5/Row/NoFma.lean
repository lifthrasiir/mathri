/-
`mathri_erfcf_p5` without FMA (docs/erfcf.md): the rows and the scheme of `Mathri.Erfc.F32.P5.Row.Gen`, each step a
product and a sum, by the same checks; outside the cells `0`, `1` and `2` where they are the results, else the
program of `Mathri.Erfc.F32.P5.NoFma.Gen`. Within `2^5` ulp of `erfc x` in round-to-nearest, with no axiom. In
the other modes it runs `mathri_erfcf_cr` without FMA, within one ulp in every mode (`p5_any`).
-/
module

public import Mathri.Erfc.F32.Row.Cert
public import Mathri.Erfc.F32.Row.Data
public import Mathri.Erfc.F32.Row.Shell
public import Mathri.Erfc.F32.Row.Spec
public import Mathri.Erfc.F32.P5.NoFma.Gen
public import Mathri.Erfc.F32.Alt
public import Mathri.Erfc.F32.CR.Any

@[expose] public section

namespace Mathri.Erfc.F32.P5.Row.NoFma

open Mathri.Erfc Mathri.Erfc.F32.Row

/-- What runs outside the cells: `0`, `1` and `2` where they are the results, else the older program. -/
def slow : Mathri.IR.Fn1 := erfcfShellFn P5.NoFma.Gen.fn "erfcf_p5_nf_full" "erfcf_p5_nf_shell"

/-- `mathri_erfcf_p5` without FMA, `2^5` ulp in round-to-nearest. -/
def p5 : CertifiedErfcf where
  fn := erfcfCubFn false Data.T 775 slow "erfcf_p5_nf_shell" "mathri_erfcf_p5"
  p := 5
  theorem_ := "Mathri.Erfc.F32.P5.Row.NoFma.p5"
  sound := by
    rw [show (erfcfCubFn false Data.T 775 slow "erfcf_p5_nf_shell" "mathri_erfcf_p5").run = _ from
      funext (erfcfCubFn_run false Data.T (by norm_num) _ _ _)]
    exact erfcfCub_spec Cert.ok (erfcfShellFn_ulp (p := 5) P5.NoFma.Gen.p5.sound _ _)

/-- `p5`, with `mathri_erfcf_cr` outside round-to-nearest, keeps its promise in every mode. -/
theorem p5_any (m : Mathri.IR.Mode) :
    ErfcSpec32 (p5.fn.runAlt Mathri.Erfc.F32.CR.Any.certified0.fn m) 5 :=
  erfcf_alt p5 Mathri.Erfc.F32.CR.Any.certified0 Mathri.Erfc.F32.CR.Any.any (by decide) m

end Mathri.Erfc.F32.P5.Row.NoFma
