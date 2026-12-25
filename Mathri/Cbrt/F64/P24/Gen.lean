/-
`mathri_cbrt_p24` (docs/cbrt.md): the binary64 `cbrt` within `2^24` ulp with no axiom: the table reduction
of `mathri_cbrt_cr` and a polynomial of degree 2 (`Mathri.Cbrt.F64.tabFn_spec`);
`p24NoFma`, the same without FMA. The integer program of `mathri_cbrt_cr` serves the inputs that are
not normal, and in the other rounding modes every finite input (`alt`, `Mathri.AltMode64`).
-/
module

public import Mathri.Cbrt.F64.Tab
public import Mathri.Cbrt.F64.CR.Any
public import Mathri.Cbrt.F64.Any
public import Mathri.Cbrt.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Cbrt.F64.P24.Gen

/-- Within `2^24` ulp. -/
def p24 : CertifiedCbrt where
  fn := tabFn true .d2 fn "cbrt_p24_slow" "mathri_cbrt_p24"
  p := 24
  theorem_ := "Mathri.Cbrt.F64.P24.Gen.p24"
  sound := tabFn_spec true .d2 (CR.Any.near (by decide)) _ _

/-- Within `2^24` ulp, without FMA. -/
def p24NoFma : CertifiedCbrt where
  fn := tabFn false .d2 fn "cbrt_p24_slow" "mathri_cbrt_p24"
  p := 24
  theorem_ := "Mathri.Cbrt.F64.P24.Gen.p24NoFma"
  sound := tabFn_spec false .d2 (CR.Any.near (by decide)) _ _

/-- The program of the directed modes: the FMA-free `mathri_cbrt_cr` under another C name. -/
def anyFn : Mathri.IR.Fn1D := ⟨"mathri_cbrt_p24_any", fn.body⟩

/-- `mathri_cbrt_p24` outside round-to-nearest: `mathri_cbrt_p24_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p24, anyFn,
    Any.finBound, fun m _ => Any.alt_spec p24.sound (fun m' => CR.Any.any (by decide) m') m,
    "Mathri.Cbrt.F64.P24.Gen.alt"⟩

/-- The same without FMA. -/
def altNoFma : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p24NoFma, anyFn,
    Any.finBound, fun m _ => Any.alt_spec p24NoFma.sound (fun m' => CR.Any.any (by decide) m') m,
    "Mathri.Cbrt.F64.P24.Gen.altNoFma"⟩

end Mathri.Cbrt.F64.P24.Gen
