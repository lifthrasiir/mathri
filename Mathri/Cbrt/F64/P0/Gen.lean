/-
`mathri_cbrt_p0` (docs/cbrt.md): the binary64 `cbrt` within one ulp with no axiom: the table reduction
of `mathri_cbrt_cr` and a polynomial of degree 5, with the rest `lam` of the table (`Mathri.Cbrt.F64.tabFn_spec`);
`p0NoFma`, the same without FMA. In round-to-nearest the integer program of `mathri_cbrt_cr` serves
non-normal inputs. In directed modes every finite input uses just the point of its Newton step
(`alt`, `Mathri.AltMode64`).
-/
module

public import Mathri.Cbrt.F64.Tab
public import Mathri.Cbrt.F64.CR.Any
public import Mathri.Cbrt.F64.P0.Point
public import Mathri.Cbrt.F64.Any
public import Mathri.Cbrt.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Cbrt.F64.P0.Gen

/-- Within one ulp. -/
def p0 : CertifiedCbrt where
  fn := tabFn true .d5 fn "cbrt_p0_slow" "mathri_cbrt_p0"
  p := 0
  theorem_ := "Mathri.Cbrt.F64.P0.Gen.p0"
  sound := tabFn_spec true .d5 (CR.Any.near (by decide)) _ _

/-- Within one ulp, without FMA. -/
def p0NoFma : CertifiedCbrt where
  fn := tabFn false .d5 fn "cbrt_p0_slow" "mathri_cbrt_p0"
  p := 0
  theorem_ := "Mathri.Cbrt.F64.P0.Gen.p0NoFma"
  sound := tabFn_spec false .d5 (CR.Any.near (by decide)) _ _

/-- In the directed modes the first word of the integer step suffices. -/
def anyFn : Mathri.IR.Fn1D := pointFn "mathri_cbrt_p0_any"

/-- `mathri_cbrt_p0` outside round-to-nearest: `mathri_cbrt_p0_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p0, anyFn,
    Any.finBound, fun m _ => Any.alt_spec p0.sound (pointFn_spec "mathri_cbrt_p0_any") m,
    "Mathri.Cbrt.F64.P0.Gen.alt"⟩

/-- The same without FMA. -/
def altNoFma : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p0NoFma, anyFn,
    Any.finBound, fun m _ => Any.alt_spec p0NoFma.sound (pointFn_spec "mathri_cbrt_p0_any") m,
    "Mathri.Cbrt.F64.P0.Gen.altNoFma"⟩

end Mathri.Cbrt.F64.P0.Gen
