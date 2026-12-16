/-
`mathri_tanf_p3`: binary32 `tan` on every binary32 input within 2^3 ulp, in binary32 arithmetic
with FMA (`Mathri.Tan.tanQFullIR`): the reductions and the kernel of `mathri_sinf_p0` on the
constants of `mathri_cosf_p0` (`Mathri.Cos.F32.P0.Gen`, whose rows and budget serve `sin` and
`cos` alike), one reduction for both, and a binary32 division.

Outside round-to-nearest it runs `mathri_tanf_p0`, faithful in every mode (`any`).
-/
module

public import Mathri.Tan.F32.P3.Fn
public import Mathri.Tan.F32.P3.Alt
public import Mathri.Cos.F32.P0.Gen
public import Mathri.Tan.F32.P0.Gen

@[expose] public section

namespace Mathri.Tan.F32.P3.Gen

open Mathri.Sin Mathri.Cos Mathri.Tan

/-- The certified function. -/
def fn : Mathri.IR.Fn1 :=
  tanQFullFn Mathri.Cos.F32.P0.Gen.P Mathri.Cos.F32.P0.Gen.R "mathri_tanf_p3"

theorem tan_spec : TanSpecFull fn.run 3 := by
  open Mathri.Cos.F32.P0.Gen in
  exact tanQFullIR_spec P R "mathri_tanf_p3" "mathri_sinf_p0" "mathri_cosf_p0"
    (sinQFullIR_spec P R _ P_ok R_ok pi_lo pi_hi hrel habs habs2 hnum hrel' habs' habs2' hnum')
    (sinQIR_spec P _ P_ok pi_lo pi_hi hrel habs habs2 hnum) cos_spec
    (fun x hx hM => cosQSF_spec P P_ok P_cos pi_lo pi_hi hrel habs habs2 hnum x hx hM)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def certified : CertifiedTanFull := ⟨fn, 3, "Mathri.Tan.F32.P3.Gen.tan_spec", tan_spec⟩

/-- `certified` in round-to-nearest, `mathri_tanf_p0` in the other modes, keeps the promise of
`p3` in every mode. -/
theorem any (m : Mathri.IR.Mode) :
    TanSpecFull (certified.fn.runAlt Mathri.Tan.F32.P0.Gen.certified.fn m) 3 :=
  tanf_alt certified Mathri.Tan.F32.P0.Gen.certified Mathri.Tan.F32.P0.Gen.any (by decide) m

end Mathri.Tan.F32.P3.Gen
