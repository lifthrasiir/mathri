/-
`mathri_cbrt_p15` (docs/cbrt.md): the binary64 `cbrt` within `2^15` ulp with no axiom: the table reduction
of `mathri_cbrt_cr` and a polynomial of degree 3 (`Mathri.Cbrt.F64.tabFn_spec`);
`p15NoFma`, the same without FMA. The integer program of `mathri_cbrt_cr` serves the inputs that are
not normal, and in the other rounding modes every finite input (`alt`, `Mathri.AltMode64`).
-/
module

public import Mathri.Cbrt.F64.Tab
public import Mathri.Cbrt.F64.CR.Any
public import Mathri.Cbrt.F64.Any
public import Mathri.Cbrt.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Cbrt.F64.P15.Gen

/-- Within `2^15` ulp. -/
def p15 : CertifiedCbrt where
  fn := tabFn true .d3 fn "cbrt_p15_slow" "mathri_cbrt_p15"
  p := 15
  theorem_ := "Mathri.Cbrt.F64.P15.Gen.p15"
  sound := tabFn_spec true .d3 (CR.Any.near (by decide)) _ _

/-- Within `2^15` ulp, without FMA. -/
def p15NoFma : CertifiedCbrt where
  fn := tabFn false .d3 fn "cbrt_p15_slow" "mathri_cbrt_p15"
  p := 15
  theorem_ := "Mathri.Cbrt.F64.P15.Gen.p15NoFma"
  sound := tabFn_spec false .d3 (CR.Any.near (by decide)) _ _

/-- The program of the directed modes: the FMA-free `mathri_cbrt_cr` under another C name. -/
def anyFn : Mathri.IR.Fn1D := ⟨"mathri_cbrt_p15_any", fn.body⟩

/-- `mathri_cbrt_p15` outside round-to-nearest: `mathri_cbrt_p15_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p15, anyFn,
    Any.finBound, fun m _ => Any.alt_spec p15.sound (fun m' => CR.Any.any (by decide) m') m,
    "Mathri.Cbrt.F64.P15.Gen.alt"⟩

/-- The same without FMA. -/
def altNoFma : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p15NoFma, anyFn,
    Any.finBound, fun m _ => Any.alt_spec p15NoFma.sound (fun m' => CR.Any.any (by decide) m') m,
    "Mathri.Cbrt.F64.P15.Gen.altNoFma"⟩

end Mathri.Cbrt.F64.P15.Gen
