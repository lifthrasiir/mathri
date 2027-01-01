/-
The binary64 cbrt within one ulp. Use the quintic in round-to-nearest, the
sextic and a corrected sum in directed modes. Both share the cold path.
-/
module

public import Mathri.Cbrt.F64.Tab
public import Mathri.Cbrt.F64.CR.Any
public import Mathri.Cbrt.F64.P0.Fast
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

/-- The corrected sum in the directed modes, on normal inputs. -/
def alt : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p0, fastFn true,
    Mathri.wEvery64, fun m hm => Any.alt_of_directed p0.sound m
      (fun hn => fast_spec m true (hm.resolve_left hn)), "Mathri.Cbrt.F64.P0.Gen.alt"⟩

/-- The same without FMA. -/
def altNoFma : Mathri.AltMode64 :=
  ⟨Cbrt.cbrt, Any.cbrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofCbrt p0NoFma, fastFn false,
    Mathri.wEvery64, fun m hm => Any.alt_of_directed p0NoFma.sound m
      (fun hn => fast_spec m false (hm.resolve_left hn)), "Mathri.Cbrt.F64.P0.Gen.altNoFma"⟩

end Mathri.Cbrt.F64.P0.Gen
