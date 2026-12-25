/-
`mathri_rsqrt_p2` (docs/rsqrt.md): the binary64 `rsqrt` within `2^2` ulp, `√x·(1/x)` in
binary64 arithmetic (`Mathri.Rsqrt.F64.P2.sideFn_spec`), with `1/√x` as the slow path
(`Mathri.Rsqrt.F64.P2.fn_spec`), with no axiom. It uses no FMA, so it serves both ladders. Outside round-to-nearest it runs `mathri_rsqrt_cr` on every
finite input (`alt`, `Mathri.AltMode64`).
-/
module

public import Mathri.Rsqrt.F64.P2.Quick
public import Mathri.Rsqrt.F64.P2.Spec
public import Mathri.Rsqrt.F64.CR.Any
public import Mathri.Rsqrt.Promise
public import Mathri.Promise.Alt64

@[expose] public section

namespace Mathri.Rsqrt.F64.P2.Gen

/-- Within `2^2` ulp. -/
def p2 : CertifiedRsqrt where
  fn := sideFn fn "rsqrt_p2_slow" "mathri_rsqrt_p2"
  p := 2
  theorem_ := "Mathri.Rsqrt.F64.P2.Gen.p2"
  sound := sideFn_spec fn_spec _ _

/-- The program of the directed modes: the integer program of `mathri_rsqrt_cr` under another C name. -/
def anyFn : Mathri.IR.Fn1D := ⟨"mathri_rsqrt_p2_any", Mathri.Rsqrt.F64.fn.body⟩

/-- `mathri_rsqrt_p2` outside round-to-nearest: `mathri_rsqrt_p2_any` on every finite input. -/
def alt : Mathri.AltMode64 :=
  ⟨rsqrt, rsqrtOn, fun _ a => by cases a <;> exact Iff.rfl, ofRsqrt p2, anyFn,
    Mathri.Rsqrt.F64.CR.Any.finBound,
    fun m _ => Mathri.Rsqrt.F64.CR.Any.alt_spec (by norm_num) (sideFn_spec fn_spec _ _)
      (fun m' => Mathri.Rsqrt.F64.CR.Any.any m') m, "Mathri.Rsqrt.F64.P2.Gen.alt"⟩

end Mathri.Rsqrt.F64.P2.Gen
