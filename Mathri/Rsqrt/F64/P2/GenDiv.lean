/-
`mathri_rsqrt_p2_div` (docs/rsqrt.md): the binary64 `rsqrt` within `2^2` ulp, `1/√x` in binary64 arithmetic
(`Mathri.Rsqrt.F64.P2.fn_spec`), with no axiom and no FMA. The SPMD versions of `mathri_rsqrt_p2` run it: the
root and the division of `√x·(1/x)` side by side gain nothing in a vector, whose divider takes one at a time,
and its test of the range costs. Outside round-to-nearest it runs `mathri_rsqrt_cr` on every finite input, as
`mathri_rsqrt_p2` does.
-/
module

public import Mathri.Rsqrt.F64.P2.Spec
public import Mathri.Rsqrt.F64.CR.Any
public import Mathri.Rsqrt.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Rsqrt.F64.P2.GenDiv

/-- Within `2^2` ulp. -/
def p2 : CertifiedRsqrt where
  fn := ⟨"mathri_rsqrt_p2_div", fn.body⟩
  p := 2
  theorem_ := "Mathri.Rsqrt.F64.P2.GenDiv.p2"
  sound := fn_spec

/-- The program of the directed modes: the integer program of `mathri_rsqrt_cr` under another C name. -/
def anyFn : Mathri.IR.Fn1D := ⟨"mathri_rsqrt_p2_div_any", Mathri.Rsqrt.F64.fn.body⟩

/-- `mathri_rsqrt_p2_div` outside round-to-nearest: `mathri_rsqrt_p2_div_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨rsqrt, rsqrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofRsqrt p2, anyFn,
    Mathri.Rsqrt.F64.CR.Any.finBound,
    fun m _ => Mathri.Rsqrt.F64.CR.Any.alt_spec (by norm_num) fn_spec
      (fun m' => Mathri.Rsqrt.F64.CR.Any.any m') m, "Mathri.Rsqrt.F64.P2.GenDiv.alt"⟩

end Mathri.Rsqrt.F64.P2.GenDiv
