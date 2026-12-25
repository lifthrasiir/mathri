/-
`mathri_cexpm1f_pn0`: the binary64 `cexpm1` at the argument, each part rounded once; within an ulp of the
modulus (`Mathri.Complex.Expm1.F32.Core`).
-/
module

public import Mathri.Complex.Expm1.F64.PN3.Fn
public import Mathri.Complex.Expm1.F32.Core

@[expose] public section

namespace Mathri.Complex.Expm1.F32.PN0

open Mathri.IR Mathri.Complex.Expm1

section

variable (e : Mathri.Exp.CertifiedExpCR) (m : Mathri.Expm1.CertifiedExpm1CR)
  (s : Mathri.Sin.CertifiedSin64CR) (c : Mathri.Cos.CertifiedCos64CR)

/-- The program: `e`, `m`, `s` and `c` are the binary64 `exp`, `expm1`, `sin` and `cos`, correctly
rounded. -/
def fn : Fn2I := viaF64 "mathri_cexpm1f_pn0" "cexpm1f_d" (F64.PN3.fn e m s c)

/-- **`cexpm1f_pn0`.** Each part within `1/2 + 2^-23` ulp of the modulus at every finite argument, and
the special values. -/
theorem fn_spec :
    Cm1Spec32 Complex.exp 1 (fn e m s c).run (1 / 2 + 2 ^ (-23 : ℤ)) :=
  (viaF64_sound _ _ (by norm_num) (F64.PN3.fn_spec e m s c)).mono (by norm_num)

/-- `mathri_cexpm1f_pn0` on certified functions. -/
def impl : CImpl cexpm1f where
  fn := fn e m s c
  p := 0
  theorem_ := "Mathri.Complex.Expm1.F32.PN0.fn_spec"
  sound := (fn_spec e m s c).mono (by norm_num)

end

end Mathri.Complex.Expm1.F32.PN0
