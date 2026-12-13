/-
The FMA-free variants of the certified functions (`Mathri.Registry` attaches them to their
programs): the C prints the original under `#if MATHRI_FMA` and the variant under `#else`
(`MathriEmit`). A function with an FMA and no variant here exists only
on targets with hardware FMA; one without an FMA needs none.

Each variant has the original's name and promise (domain and accuracy), with its own proof.
-/
module

public import Mathri.Sin.F32.NoFma
public import Mathri.Cos.F32.NoFma
public import Mathri.Sin.F64.NoFma
public import Mathri.Cos.F64.NoFma
public import Mathri.Cos.F64.CR.NoFma
public import Mathri.Tan.F64.NoFma
public import Mathri.Tan.F64.CR.Fn
public import Mathri.Log.F32.Inst
public import Mathri.Log.F64.Inst
public import Mathri.Log2.F64.P1.Gen
public import Mathri.Log.F64.P1.Gen
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp.F64.Inst
public import Mathri.Hypot.F64.CR.Gen
public import Mathri.Asinh.F64.CR.NoFma
public import Mathri.Sinh.F64.NoFma

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin

def forSin (c : CertifiedSin) : Option CertifiedSin := sinfOf c

def forSinFull (c : CertifiedSinFull) : Option CertifiedSinFull := sinfFullOf c

def forSinCR (_ : CertifiedSinCR) : Option CertifiedSinCR := none

def forCos (c : Mathri.Cos.CertifiedCos) : Option Mathri.Cos.CertifiedCos := cosfOf c

def forCosFull (c : Mathri.Cos.CertifiedCosFull) : Option Mathri.Cos.CertifiedCosFull :=
  cosfFullOf c

def forCosCR (_ : Mathri.Cos.CertifiedCosCR) : Option Mathri.Cos.CertifiedCosCR := none

def forSin64 (c : CertifiedSin64) : Option CertifiedSin64 :=
  if c.fn.body.hasFma then sinOf c else none

def forSin64CR (c : CertifiedSin64CR) : Option CertifiedSin64CR :=
  if c.fn.body.hasFma then some (sinCROf c) else none

def forCos64 (c : Mathri.Cos.CertifiedCos64) : Option Mathri.Cos.CertifiedCos64 :=
  if c.fn.body.hasFma then Mathri.Cos.cosOf c else none

def forCos64CR (c : Mathri.Cos.CertifiedCos64CR) : Option Mathri.Cos.CertifiedCos64CR :=
  if c.fn.body.hasFma then some (Mathri.Cos.cosCROf c) else none

def forTan64 (c : Mathri.Tan.CertifiedTan64) : Option Mathri.Tan.CertifiedTan64 :=
  if c.fn.body.hasFma then Mathri.Tan.tanOf c else none

/-- Without FMA the fast path's quotient is too loose for a useful test (`nfTanPair_spec`, `2^-56`):
the correctly rounded `tan` runs its accurate path alone, which has no FMA. -/
def forTan64CR (c : Mathri.Tan.CertifiedTan64CR) : Option Mathri.Tan.CertifiedTan64CR :=
  if c.fn.body.hasFma then
    some ⟨Mathri.Tan.tanAccFn c.fn.name, "Mathri.Tan.tanAccFn_spec", Mathri.Tan.tanAccFn_spec c.fn.name⟩
  else none

/-- The faithful binary32 `log2`'s variant: the same polynomial without FMA. -/
def forLog2fP0 (_ : Mathri.Log2.CertifiedLog2f) : Option Mathri.Log2.CertifiedLog2f :=
  some Mathri.Log2.F32.Inst.p0NoFma

/-- The faithful binary32 `log`'s variant: the same polynomial without FMA. -/
def forLogfP0 (_ : Mathri.Log.CertifiedLogf) : Option Mathri.Log.CertifiedLogf :=
  some Mathri.Log.F32.Inst.p0NoFma

/-- The binary64 `log2_p0`'s variant: the same tables and coefficients, the body without FMA. -/
def forLog2P0 (_ : Mathri.Log2.CertifiedLog2) : Option Mathri.Log2.CertifiedLog2 :=
  some Mathri.Log2.F64.Inst.p0NoFma

/-- The binary64 `log_p0`'s variant, as `forLog2P0`, with the product by `log 2` without FMA. -/
def forLogP0 (_ : Mathri.Log.CertifiedLog) : Option Mathri.Log.CertifiedLog :=
  some Mathri.Log.F64.Inst.p0NoFma

/-- The binary64 `log2_p1`'s variant: the same tables, the exact products split, and the shell of
`cr` in place of `p0`. -/
def forLog2P1 (_ : Mathri.Log2.CertifiedLog2) : Option Mathri.Log2.CertifiedLog2 :=
  some Mathri.Log2.F64.P1.Gen.p1NoFma

/-- The binary64 `log_p1`'s variant, as `forLog2P1`. -/
def forLogP1 (_ : Mathri.Log.CertifiedLog) : Option Mathri.Log.CertifiedLog :=
  some Mathri.Log.F64.P1.Gen.p1NoFma

/-- The correctly rounded binary64 `log2`'s variant: the accurate path alone. -/
def forLog2CR (_ : Mathri.Log2.CertifiedLog2CR) : Option Mathri.Log2.CertifiedLog2CR :=
  some Mathri.Log2.F64.Inst.crNoFma

/-- The correctly rounded binary64 `log`'s variant: the accurate path alone. -/
def forLogCR (_ : Mathri.Log.CertifiedLogCR) : Option Mathri.Log.CertifiedLogCR :=
  some Mathri.Log.F64.Inst.crNoFma

/-- The binary64 `exp2_p0`'s variant: the table product without FMA. -/
def forExp2P0 (_ : Mathri.Exp2.CertifiedExp2) : Option Mathri.Exp2.CertifiedExp2 :=
  some Mathri.Exp2.F64.Inst.p0NoFma

/-- The binary64 `exp2_cr`'s variant: the table product without FMA. -/
def forExp2CR (_ : Mathri.Exp2.CertifiedExp2CR) : Option Mathri.Exp2.CertifiedExp2CR :=
  some Mathri.Exp2.F64.Inst.crNoFma

/-- The binary64 `exp_p0`'s variant: the reduction and the table product without FMA. -/
def forExpP0 (_ : Mathri.Exp.CertifiedExp) : Option Mathri.Exp.CertifiedExp :=
  some Mathri.Exp.F64.Inst.p0NoFma

/-- The binary64 `exp_cr`'s variant: the reduction and the table product without FMA. -/
def forExpCR (_ : Mathri.Exp.CertifiedExpCR) : Option Mathri.Exp.CertifiedExpCR :=
  some Mathri.Exp.F64.Inst.crNoFma

/-- The correctly rounded binary64 `hypot`'s variant: the errors of the squares by Dekker's
square. -/
def forHypotCR (_ : Mathri.Hypot.CertifiedHypotCR) : Option Mathri.Hypot.CertifiedHypotCR :=
  some Mathri.Hypot.F64.CR.Gen.crNoFma

/-- The correctly rounded binary64 `asinh`'s variant: the accurate path alone. -/
def forAsinhCR (_ : Mathri.Asinh.CertifiedAsinhCR) : Option Mathri.Asinh.CertifiedAsinhCR :=
  some Mathri.Asinh.F64.CR.NoFma.asinh_crNoFma

/-- The correctly rounded binary64 `acosh`'s variant: the accurate path alone. -/
def forAcoshCR (_ : Mathri.Asinh.CertifiedAcoshCR) : Option Mathri.Asinh.CertifiedAcoshCR :=
  some Mathri.Asinh.F64.CR.NoFma.acosh_crNoFma

/-- The correctly rounded binary64 `atanh`'s variant: the accurate path alone. -/
def forAtanhCR (_ : Mathri.Asinh.CertifiedAtanhCR) : Option Mathri.Asinh.CertifiedAtanhCR :=
  some Mathri.Asinh.F64.CR.NoFma.atanh_crNoFma

/-- The binary64 `sinh_p0`'s variant: exp's FMA-free kernel, and the big path's square by Dekker's product. -/
def forSinhP0 (_ : Mathri.Sinh.CertifiedSinh) : Option Mathri.Sinh.CertifiedSinh :=
  some Mathri.Sinh.F64.NoFma.sinh_p0NoFma

/-- The binary64 `cosh_p0`'s variant: exp's FMA-free kernel, and the big path's square by Dekker's product. -/
def forCoshP0 (_ : Mathri.Sinh.CertifiedCosh) : Option Mathri.Sinh.CertifiedCosh :=
  some Mathri.Sinh.F64.NoFma.cosh_p0NoFma

/-- The binary64 `tanh_p0`'s variant: exp's FMA-free kernel, Horner's scheme without FMA, and the quotient's remainder from split products. -/
def forTanhP0 (_ : Mathri.Sinh.CertifiedTanh) : Option Mathri.Sinh.CertifiedTanh :=
  some Mathri.Sinh.F64.NoFma.tanh_p0NoFma

/-- The binary64 `sinh_cr`'s variant: exp's FMA-free kernel, and the big path's square by Dekker's product. -/
def forSinhCR (_ : Mathri.Sinh.CertifiedSinhCR) : Option Mathri.Sinh.CertifiedSinhCR :=
  some Mathri.Sinh.F64.NoFma.sinh_crNoFma

/-- The binary64 `cosh_cr`'s variant: exp's FMA-free kernel, and the big path's square by Dekker's product. -/
def forCoshCR (_ : Mathri.Sinh.CertifiedCoshCR) : Option Mathri.Sinh.CertifiedCoshCR :=
  some Mathri.Sinh.F64.NoFma.cosh_crNoFma

/-- The binary64 `tanh_cr`'s variant: exp's FMA-free kernel, Horner's scheme without FMA, and the quotient's remainder from split products. -/
def forTanhCR (_ : Mathri.Sinh.CertifiedTanhCR) : Option Mathri.Sinh.CertifiedTanhCR :=
  some Mathri.Sinh.F64.NoFma.tanh_crNoFma

end Mathri.NoFma
