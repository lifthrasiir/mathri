/-
Every certified function, in the order `mathri-emit` prints them. Add a generated module here.

Naming: `mathri_<func>_p<prec>` is the version correct on every input (`_cr` instead of `_p-1` for
correct rounding); any other suffix marks a work version, restricted to a domain (`_m256`: on
`|x| ≤ 256`) or kept for measurements (`_cut256`: Payne–Hanek from `2^8` up).
-/
import Mathri.Gen.MathriSinfP3M256
import Mathri.Gen.MathriSinfP5M256
import Mathri.Gen.MathriSinfP3M32768
import Mathri.Gen.MathriSinfP0M32768
import Mathri.Gen.MathriSinfP3
import Mathri.Gen.MathriSinfP0
import Mathri.Gen.MathriSinfP3Cut256
import Mathri.Gen.MathriSinfP3Cut4
import Mathri.Gen.MathriSinfCR
import Mathri.Gen.MathriCosfP0M32768
import Mathri.Gen.MathriCosfP0
import Mathri.Gen.MathriCosfP3
import Mathri.Gen.MathriCosfP3M256
import Mathri.Gen.MathriCosfP3M32768
import Mathri.Gen.MathriCosfP5M256
import Mathri.Gen.MathriCosfCR
import Mathri.Gen.MathriSinP0
import Mathri.Gen.MathriSinP2
import Mathri.Gen.MathriSinP10
import Mathri.Gen.MathriSinP29
import Mathri.Gen.MathriSinP29F32
import Mathri.Gen.MathriSinCRAcc
import Mathri.Gen.MathriSinCR
import Mathri.Gen.MathriCosP0
import Mathri.Gen.MathriCosP2
import Mathri.Gen.MathriCosP10
import Mathri.Gen.MathriCosP29
import Mathri.Gen.MathriCosCR
import Mathri.Gen.MathriCosCRAcc
import Mathri.Gen.MathriTanP0
import Mathri.Gen.MathriTanP2
import Mathri.Gen.MathriTanP10
import Mathri.Gen.MathriTanP29
import Mathri.Gen.MathriTanCR
import Mathri.Gen.MathriTanCRAcc
import Mathri.Tan.F32Inst
import Mathri.Pi.F32Inst
import Mathri.Pi.F64Inst

namespace Mathri.Gen

def all : List Mathri.Sin.CertifiedSin := [
  MathriSinfP3M256.certified,
  MathriSinfP5M256.certified,
  MathriSinfP3M32768.certified,
  MathriSinfP0M32768.certified
]

def allFull : List Mathri.Sin.CertifiedSinFull := [
  MathriSinfP3.certified,
  MathriSinfP0.certified,
  MathriSinfP3Cut256.certified,
  MathriSinfP3Cut4.certified
]

def allCR : List Mathri.Sin.CertifiedSinCR := [
  MathriSinfCR.certified
]

def allCos : List Mathri.Cos.CertifiedCos := [
  MathriCosfP3M256.certified,
  MathriCosfP5M256.certified,
  MathriCosfP3M32768.certified,
  MathriCosfP0M32768.certified
]

def allCosFull : List Mathri.Cos.CertifiedCosFull := [
  MathriCosfP3.certified,
  MathriCosfP0.certified
]

def allCosCR : List Mathri.Cos.CertifiedCosCR := [
  MathriCosfCR.certified
]

def all64 : List Mathri.Sin.CertifiedSin64 := [
  MathriSinP0.certified,
  MathriSinP2.certified,
  MathriSinP10.certified,
  MathriSinP29.certified,
  MathriSinP29F32.certified
]

def allCR64 : List Mathri.Sin.CertifiedSin64CR := [
  MathriSinCR.certified,
  MathriSinCRAcc.certified
]

def allCos64 : List Mathri.Cos.CertifiedCos64 := [
  MathriCosP0.certified,
  MathriCosP2.certified,
  MathriCosP10.certified,
  MathriCosP29.certified
]

def allCosCR64 : List Mathri.Cos.CertifiedCos64CR := [
  MathriCosCR.certified,
  MathriCosCRAcc.certified
]

def allTan64 : List Mathri.Tan.CertifiedTan64 := [
  MathriTanP0.certified,
  MathriTanP2.certified,
  MathriTanP10.certified,
  MathriTanP29.certified
]

def allTanCR64 : List Mathri.Tan.CertifiedTan64CR := [
  MathriTanCR.certified,
  MathriTanCRAcc.certified
]

def allTanFull : List Mathri.Tan.CertifiedTanFull := [
  Mathri.Tan.F32Inst.p0
]

def allTanCR : List Mathri.Tan.CertifiedTanCR := [
  Mathri.Tan.F32Inst.cr
]

def allPi32 : List Mathri.Pi.CertifiedPi32 := [
  Mathri.Pi.F32Inst.sinpif_p0,
  Mathri.Pi.F32Inst.sinpif_cr,
  Mathri.Pi.F32Inst.cospif_p0,
  Mathri.Pi.F32Inst.cospif_cr,
  Mathri.Pi.F32Inst.tanpif_p0,
  Mathri.Pi.F32Inst.tanpif_cr
]

def allPi64 : List Mathri.Pi.CertifiedPi64 := [
  Mathri.Pi.F64Inst.sinpi_p0,
  Mathri.Pi.F64Inst.sinpi_cr,
  Mathri.Pi.F64Inst.cospi_p0,
  Mathri.Pi.F64Inst.cospi_cr,
  Mathri.Pi.F64Inst.tanpi_p0
]

/-- Every certified function, for the printer and the tests. -/
def fns : List Mathri.IR.Fn1 :=
  all.map (·.fn) ++ allFull.map (·.fn) ++ allCR.map (·.fn) ++ allCos.map (·.fn) ++
    allCosFull.map (·.fn) ++ allCosCR.map (·.fn) ++ allTanFull.map (·.fn) ++ allTanCR.map (·.fn) ++
    allPi32.map (·.fn)

/-- Every certified binary64 function. -/
def fns64 : List Mathri.IR.Fn1D :=
  all64.map (·.fn) ++ allCR64.map (·.fn) ++ allCos64.map (·.fn) ++ allCosCR64.map (·.fn) ++
    allTan64.map (·.fn) ++ allTanCR64.map (·.fn) ++ allPi64.map (·.fn)

end Mathri.Gen
