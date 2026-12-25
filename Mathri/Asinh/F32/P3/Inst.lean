/-
`mathri_asinhf_p3` and `mathri_acoshf_p3`: within `2^3` ulp in
round-to-nearest with no axiom, in binary32 arithmetic with FMA and no table, on the half-angle kernel
(`Mathri.Asinh.F32.HalfFn`), with `<f>_p0` on the other inputs. Outside round-to-nearest they run `<f>_p0`
(`MATHRI_RM_ALT`, `<f>_p3_any`), faithful in every mode.
-/
module

public import Mathri.Asinh.F32.HalfSpec
public import Mathri.Asinh.F32.P0.Inst
public import Mathri.Asinh.F32.P2.Inst
public import Mathri.Asinh.Promise

@[expose] public section

namespace Mathri.Asinh.F32.P3.Inst

open Mathri.Asinh Mathri.Asinh.F32.P0.Inst

theorem bound : 101 / 100 * (1 / 2 ^ 28) + 785 / 100 * hU ≤ 2 ^ (3 : ℤ) * 2 ^ (-24 : ℤ) := by
  unfold hU; norm_num

def asinhf_p3 : CertifiedAsinhf where
  fn := asHalfFn hp4 asinhf_p0.fn "mathri_asinhf_p3"
  p := 3
  theorem_ := "Mathri.Asinh.F32.P3.Inst.asinhf_p3"
  sound := asHalfFn_spec hq4_ok (by norm_num) (by norm_num) (by norm_num) bound asinhf_p0.sound _

/-- `asinhf_p3` in every rounding mode: `asinhf_p0` outside round-to-nearest. -/
theorem asinhf_p3_any (m : IR.Mode) : AsinhSpec32 (asinhf_p3.fn.runAlt asinhf_p0.fn m) 3 :=
  asinhf_alt _ _ asinhf_p0_any (by decide) m

def acoshf_p3 : CertifiedAcoshf where
  fn := acHalfFn hp4 (coldFn acoshf_p0.fn "acoshf_p0_full") "mathri_acoshf_p3"
  p := 3
  theorem_ := "Mathri.Asinh.F32.P3.Inst.acoshf_p3"
  sound := acHalfFn_spec hq4_ok (by norm_num) (by norm_num) (by norm_num) bound
    (coldFn_acosh (p := 0) acoshf_p0.sound _) _

/-- `acoshf_p3` in every rounding mode: `acoshf_p0` outside round-to-nearest. -/
theorem acoshf_p3_any (m : IR.Mode) : AcoshSpec32 (acoshf_p3.fn.runAlt acoshf_p0.fn m) 3 :=
  acoshf_alt _ _ acoshf_p0_any (by decide) m

end Mathri.Asinh.F32.P3.Inst
