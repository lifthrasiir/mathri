/-
`mathri_erf_p4` without FMA: the rows of `Mathri.Erf.F64.P4.Row.Gen` and their checks, each step of the scheme a
product and a sum (`Mathri.Erf.erfP4Fn`). No axiom. Outside round-to-nearest `mathri_erf_p4_any` runs, the program
of `Mathri.Erf.F64.P4.Gen` (`alt`).
-/
module

public import Mathri.Erf.F64.P4.Gen
public import Mathri.Erf.F64.Alt
public import Mathri.Erf.F64.P4.Row.Cert
public import Mathri.Erf.F64.P4.Row.Data
public import Mathri.Erf.F64.P4.Row.Fn
public import Mathri.Erf.Promise

@[expose] public section

namespace Mathri.Erf.F64.P4.Row.NoFma

open Mathri.Erf Mathri.F64

/-- `mathri_erf_p4` without FMA. -/
def p4 : CertifiedErf where
  fn := erfP4Fn false Row.Data.T "mathri_erf_p4"
  p := 4
  theorem_ := "Mathri.Erf.F64.P4.Row.NoFma.p4"
  sound := erfP4Fn_spec false Cert.ok _

/-- `mathri_erf_p4` outside round-to-nearest: `mathri_erf_p4_any` on every finite input. -/
def alt : AltMode64 :=
  ⟨erf64, erfOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErf p4,
    e64QFn true Mathri.Erf.F64.P4.Data.words "mathri_erf_p4_any", 0x7ff0000000000000#64,
    fun m hm => alt64_of p4.sound (erfQ_alt64_spec true "" _ m hm), "Mathri.Erf.F64.P4.Row.NoFma.alt"⟩

end Mathri.Erf.F64.P4.Row.NoFma
