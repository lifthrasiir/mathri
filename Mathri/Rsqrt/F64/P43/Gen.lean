/-
`mathri_rsqrt_p43` (docs/rsqrt.md): the binary64 `rsqrt` within `2^43` ulp, a bit-trick seed and one
Newton step in binary64 arithmetic without FMA, with no axiom (`Mathri.Rsqrt.F64.P43.fn_spec`).
Outside round-to-nearest it runs `mathri_rsqrt_cr` under the C name `mathri_rsqrt_p43_any`.
-/
module

public import Mathri.Rsqrt.F64.P43.Spec
public import Mathri.Rsqrt.F64.CR.Any
public import Mathri.Rsqrt.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Rsqrt.F64.P43.Gen

/-- Within `2^43` ulp. -/
def p43 : CertifiedRsqrt where
  fn := fn
  p := 43
  theorem_ := "Mathri.Rsqrt.F64.P43.Gen.p43"
  sound := fn_spec

/-- The program of the directed modes: the integer program of `mathri_rsqrt_cr` under another C name. -/
def anyFn : Mathri.IR.Fn1D := ⟨"mathri_rsqrt_p43_any", Mathri.Rsqrt.F64.fn.body⟩

/-- `mathri_rsqrt_p43` outside round-to-nearest: `mathri_rsqrt_p43_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨rsqrt, rsqrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofRsqrt p43, anyFn,
    Mathri.Rsqrt.F64.CR.Any.finBound,
    fun m _ => Mathri.Rsqrt.F64.CR.Any.alt_spec (by norm_num) fn_spec
      (fun m' => Mathri.Rsqrt.F64.CR.Any.any m') m, "Mathri.Rsqrt.F64.P43.Gen.alt"⟩

end Mathri.Rsqrt.F64.P43.Gen
