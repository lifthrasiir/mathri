/-
`mathri_erfcf_p16` without FMA (docs/erfcf.md): the rows and the scheme of `Mathri.Erfc.F32.P16.Row.Gen`, each step a
product and a sum, by the same checks; outside the cells `0`, `1` and `2` where they are the results, else the
program of `Mathri.Erfc.F32.P16.NoFma.Gen`. Within `2^16` ulp of `erfc x` in round-to-nearest, with no axiom. In
the other modes it runs `mathri_erfcf_cr` without FMA, within one ulp in every mode (`p16_any`).
-/
module

public import Mathri.Erfc.F32.Row.Cert
public import Mathri.Erfc.F32.Row.Data
public import Mathri.Erfc.F32.Row.Shell
public import Mathri.Erfc.F32.Row.Spec
public import Mathri.Erfc.F32.P16.NoFma.Gen
public import Mathri.Erfc.F32.Alt
public import Mathri.Erfc.F32.CR.Any

@[expose] public section

namespace Mathri.Erfc.F32.P16.Row.NoFma

open Mathri.Erfc Mathri.Erfc.F32.Row

/-- What runs outside the cells: `0`, `1` and `2` where they are the results, else the older program. -/
def slow : Mathri.IR.Fn1 := erfcfShellFn P16.NoFma.Gen.fn "erfcf_p16_nf_full" "erfcf_p16_nf_shell"

/-- `mathri_erfcf_p16` without FMA, `2^16` ulp in round-to-nearest. -/
def p16 : CertifiedErfcf where
  fn := erfcfSqFn false Data.T 775 slow "erfcf_p16_nf_shell" "mathri_erfcf_p16"
  p := 16
  theorem_ := "Mathri.Erfc.F32.P16.Row.NoFma.p16"
  sound := by
    rw [show (erfcfSqFn false Data.T 775 slow "erfcf_p16_nf_shell" "mathri_erfcf_p16").run = _ from
      funext (erfcfSqFn_run false Data.T (by norm_num) _ _ _)]
    exact erfcfSq_spec Cert.ok (erfcfShellFn_ulp (p := 16) P16.NoFma.Gen.p16.sound _ _)

/-- `p16`, with `mathri_erfcf_cr` outside round-to-nearest, keeps its promise in every mode. -/
theorem p16_any (m : Mathri.IR.Mode) :
    ErfcSpec32 (p16.fn.runAlt Mathri.Erfc.F32.CR.Any.certified0.fn m) 16 :=
  erfcf_alt p16 Mathri.Erfc.F32.CR.Any.certified0 Mathri.Erfc.F32.CR.Any.any (by decide) m

end Mathri.Erfc.F32.P16.Row.NoFma
