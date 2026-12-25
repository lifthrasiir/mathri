/-
`mathri_cexp10m1f_pn0`: the binary64 `cexp10m1` at the argument, each part rounded once; within an ulp of the
modulus (`Mathri.Complex.Expm1.F32.Core`).
-/
module

public import Mathri.Complex.Exp10m1.F64.PN4.Fn
public import Mathri.Complex.Expm1.F32.Core

@[expose] public section

namespace Mathri.Complex.Exp10m1.F32.PN0

open Mathri.IR Mathri.Complex.Expm1

section

variable (e : Mathri.Exp10.CertifiedExp10CR) (m : Mathri.Exp10m1.CertifiedExp10m1CR)
  (s c : Mathri.Pi.CertifiedPi64)

/-- The program: `e`, `m`, `s` and `c` are the binary64 `exp10`, `exp10m1`, `sinpi` and `cospi`,
correctly rounded. -/
def fn : Fn2I := viaF64 "mathri_cexp10m1f_pn0" "cexp10m1f_d" (F64.PN4.fn e m s c)

/-- **`cexp10m1f_pn0`.** Each part within `1/2 + 2^-23` ulp of the modulus at every finite argument, and
the special values. -/
theorem fn_spec
    (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) :
    Cm1Spec32 (fun z => (10 : ℂ) ^ z) (Real.log 10) (fn e m s c).run (1 / 2 + 2 ^ (-23 : ℤ)) :=
  (viaF64_sound _ _ (by norm_num) (F64.PN4.fn_spec e m s c hs hc)).mono (by norm_num)

/-- `mathri_cexp10m1f_pn0` on certified functions. -/
def impl
    (hs : s.which = .sin ∧ s.p = none) (hc : c.which = .cos ∧ c.p = none) : CImpl cexp10m1f where
  fn := fn e m s c
  p := 0
  theorem_ := "Mathri.Complex.Exp10m1.F32.PN0.fn_spec"
  sound := (fn_spec e m s c hs hc).mono (by norm_num)

end

end Mathri.Complex.Exp10m1.F32.PN0
