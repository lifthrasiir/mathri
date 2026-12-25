/-
Automatic FMA-free variants of certified programs: each makes, from a program with FMA, a program
without FMA under the same name and with the same promise (domain and accuracy), with its own
proof, or `none`. `Mathri.Registry` puts them in the families' FMA-free ladders
(`Mathri.Registry.Fam.ladderNoFma`, through `Mathri.Registry.auto`); the C prints the original
under `#if MATHRI_FMA` and the variant under `#else` (`MathriEmit`).
-/
module

import Mathri.Sin.F32.NoFma
public import Mathri.Cos.F32.NoFma
import Mathri.Sin.F64.NoFma
import Mathri.Cos.F64.NoFma
public import Mathri.Cos.F64.CR.NoFma
public import Mathri.Tan.F64.NoFma
public import Mathri.Tan.F64.CR.NoFma
public import Mathri.Hypot.F64.CR.Gen
public import Mathri.Asinh.F64.CR.NoFma

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin

def forSin (c : CertifiedSin) : Option CertifiedSin := sinfOf c

def forCos (c : Mathri.Cos.CertifiedCos) : Option Mathri.Cos.CertifiedCos := cosfOf c

def forSin64CR (c : CertifiedSin64CR) : Option CertifiedSin64CR :=
  if c.fn.body.hasFma then some (sinCROf c) else none

def forCos64CR (c : Mathri.Cos.CertifiedCos64CR) : Option Mathri.Cos.CertifiedCos64CR :=
  if c.fn.body.hasFma then some (Mathri.Cos.cosCROf c) else none

/-- The correctly rounded binary64 `tan`'s variant: Payne–Hanek, the pair kernel and the quotient
without FMA (Dekker's products), Ziv's test, then the accurate path. -/
def forTan64CR (c : Mathri.Tan.CertifiedTan64CR) : Option Mathri.Tan.CertifiedTan64CR :=
  if c.fn.body.hasFma then
    some ⟨Mathri.Tan.nfTanCRFn c.fn.name, "Mathri.Tan.nfTanCRFn_spec", Mathri.Tan.nfTanCRFn_spec
      c.fn.name⟩
  else none

/-- The correctly rounded binary64 `hypot`'s variant: the errors of the squares by Dekker's
square. -/
def forHypotCR (_ : Mathri.Hypot.CertifiedHypotCR) : Option Mathri.Hypot.CertifiedHypotCR :=
  some Mathri.Hypot.F64.CR.Gen.crNoFma

/-- The correctly rounded binary64 `asinh`'s variant: the reduction and Ziv's test without FMA
(Dekker's products), then the accurate path. -/
def forAsinhCR (_ : Mathri.Asinh.CertifiedAsinhCR) : Option Mathri.Asinh.CertifiedAsinhCR :=
  some Mathri.Asinh.F64.CR.NoFma.asinh_crNoFma

/-- The correctly rounded binary64 `acosh`'s variant: as `forAsinhCR`. -/
def forAcoshCR (_ : Mathri.Asinh.CertifiedAcoshCR) : Option Mathri.Asinh.CertifiedAcoshCR :=
  some Mathri.Asinh.F64.CR.NoFma.acosh_crNoFma

/-- The correctly rounded binary64 `atanh`'s variant: as `forAsinhCR`. -/
def forAtanhCR (_ : Mathri.Asinh.CertifiedAtanhCR) : Option Mathri.Asinh.CertifiedAtanhCR :=
  some Mathri.Asinh.F64.CR.NoFma.atanh_crNoFma

end Mathri.NoFma
