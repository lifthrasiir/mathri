/-
`mathri_erfc_p0` with FMA: the faithful binary64 `erfc` on the rows of `mathri_erfc_cr`'s first stage
(`Mathri.Erfc.erfcRowP0Fn`). No axiom. Outside round-to-nearest `mathri_erfc_p0_any` runs on finite inputs: the same
rows in the caller's mode (`Mathri.Erfc.erfcAnyPnFn`), and elsewhere `mathri_erfc_p0_far`, whose middle range uses
the original directed kernel inside `Mathri.Erfc.ntFn`.
-/
module

public import Mathri.Erfc.F64.AnyMode.NoFma.TailSpec
public import Mathri.Erfc.F64.AnyMode.Spec
public import Mathri.Erfc.F64.AnyMode.Cert

public import Mathri.Erfc.F64.P0.Gen
public import Mathri.Erfc.F64.Alt
public import Mathri.Erfc.F64.P0.Row.Fn
public import Mathri.Erfc.F64.Row.Cert

@[expose] public section

namespace Mathri.Erfc.F64.P0.Row.Gen

open Mathri.Erfc Mathri.F64 Mathri.Erfc.F64.Row

/-- `mathri_erfc_p0` with FMA. -/
def p0 : CertifiedErfc where
  fn := erfcRowP0Fn true Data.T "mathri_erfc_p0"
  p := 0
  theorem_ := "Mathri.Erfc.F64.P0.Row.Gen.p0"
  sound := erfcRowP0Fn_spec true Cert.ok _

/-- The directed modes outside the rows. -/
def far : IR.Fn1D := ntFn (c64Fn true Erf.F64.Data.words Mathri.Erfc.F64.Data.words "") "mathri_erfc_p0_far"

theorem far_spec {m : IR.Mode} (hm : m.InC) : ErfcSpec64 (p0.fn.runAlt64 far 0x7ff0000000000000#64 m) 0 :=
  nt_alt64_spec p0.sound (by decide) _ hm (alt64_of p0.sound (erfc_alt64_spec "" _ m hm))

/-- `mathri_erfc_p0` outside round-to-nearest: `mathri_erfc_p0_any` on every finite input. -/
def alt : AltMode64 :=
  ⟨erfc64, erfcOn64, fun _ a => by cases a <;> exact Iff.rfl, ofErfc p0,
    erfcAnyPnFn Data.T far "erfc_p0_far" "mathri_erfc_p0_any", 0x7ff0000000000000#64,
    fun _ hm => erfcAnyPn_spec AnyMode.Cert.rows_ok (by decide) _ _ hm (far_spec hm), "Mathri.Erfc.F64.P0.Row.Gen.alt"⟩

end Mathri.Erfc.F64.P0.Row.Gen
