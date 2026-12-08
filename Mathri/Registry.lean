/-
Every certified function, in the order `mathri-emit` prints them. Add a new instance module here.

Naming: `mathri_<func>_p<prec>` is the version correct on every input (`_cr` instead of `_p-1` for
correct rounding); any other suffix marks a work version, restricted to a domain (`_m256`: on
`|x| ≤ 256`) or kept for measurements (`_cut256`: Payne–Hanek from `2^8` up).
-/
import Mathri.Sin.F32.P3.GenM256
import Mathri.Sin.F32.P5.GenM256
import Mathri.Sin.F32.P3.GenM32768
import Mathri.Sin.F32.P0.GenM32768
import Mathri.Sin.F32.P3.Gen
import Mathri.Sin.F32.P0.Gen
import Mathri.Sin.F32.P3.GenCut256
import Mathri.Sin.F32.P3.GenCut4
import Mathri.Sin.F32.CR.Gen
import Mathri.Cos.F32.P0.GenM32768
import Mathri.Cos.F32.P0.Gen
import Mathri.Cos.F32.P3.Gen
import Mathri.Cos.F32.P3.GenM256
import Mathri.Cos.F32.P3.GenM32768
import Mathri.Cos.F32.P5.GenM256
import Mathri.Cos.F32.CR.Gen
import Mathri.Sin.F64.P0.Gen
import Mathri.Sin.F64.P2.Gen
import Mathri.Sin.F64.P9.Gen
import Mathri.Sin.F64.P26.Gen
import Mathri.Sin.F64.P29.GenF32
import Mathri.Sin.F64.CR.GenAcc
import Mathri.Sin.F64.CR.Gen
import Mathri.Cos.F64.P0.Gen
import Mathri.Cos.F64.P2.Gen
import Mathri.Cos.F64.P9.Gen
import Mathri.Cos.F64.P26.Gen
import Mathri.Cos.F64.CR.Gen
import Mathri.Cos.F64.CR.GenAcc
import Mathri.Tan.F64.P0.Gen
import Mathri.Tan.F64.P2.Gen
import Mathri.Tan.F64.P10.Gen
import Mathri.Tan.F64.P27.Gen
import Mathri.Tan.F64.CR.Gen
import Mathri.Tan.F64.CR.GenAcc
import Mathri.Tan.F32.Inst
import Mathri.Pi.F32.Inst
import Mathri.Pi.F64.Inst
import Mathri.Exp.F32.Inst
import Mathri.Exp2.F32.Inst
import Mathri.Exp2.F64.Inst
import Mathri.Exp.F64.Inst
import Mathri.Log2.F32.Inst
import Mathri.Log2.F64.Inst

namespace Mathri.Registry

def all : List Mathri.Sin.CertifiedSin := [
  Mathri.Sin.F32.P3.GenM256.certified,
  Mathri.Sin.F32.P5.GenM256.certified,
  Mathri.Sin.F32.P3.GenM32768.certified,
  Mathri.Sin.F32.P0.GenM32768.certified
]

def allFull : List Mathri.Sin.CertifiedSinFull := [
  Mathri.Sin.F32.P3.Gen.certified,
  Mathri.Sin.F32.P0.Gen.certified,
  Mathri.Sin.F32.P3.GenCut256.certified,
  Mathri.Sin.F32.P3.GenCut4.certified
]

def allCR : List Mathri.Sin.CertifiedSinCR := [
  Mathri.Sin.F32.CR.Gen.certified
]

def allCos : List Mathri.Cos.CertifiedCos := [
  Mathri.Cos.F32.P3.GenM256.certified,
  Mathri.Cos.F32.P5.GenM256.certified,
  Mathri.Cos.F32.P3.GenM32768.certified,
  Mathri.Cos.F32.P0.GenM32768.certified
]

def allCosFull : List Mathri.Cos.CertifiedCosFull := [
  Mathri.Cos.F32.P3.Gen.certified,
  Mathri.Cos.F32.P0.Gen.certified
]

def allCosCR : List Mathri.Cos.CertifiedCosCR := [
  Mathri.Cos.F32.CR.Gen.certified
]

def all64 : List Mathri.Sin.CertifiedSin64 := [
  Mathri.Sin.F64.P0.Gen.certified,
  Mathri.Sin.F64.P2.Gen.certified,
  Mathri.Sin.F64.P9.Gen.certified,
  Mathri.Sin.F64.P26.Gen.certified,
  Mathri.Sin.F64.P29.GenF32.certified
]

def allCR64 : List Mathri.Sin.CertifiedSin64CR := [
  Mathri.Sin.F64.CR.Gen.certified,
  Mathri.Sin.F64.CR.GenAcc.certified
]

def allCos64 : List Mathri.Cos.CertifiedCos64 := [
  Mathri.Cos.F64.P0.Gen.certified,
  Mathri.Cos.F64.P2.Gen.certified,
  Mathri.Cos.F64.P9.Gen.certified,
  Mathri.Cos.F64.P26.Gen.certified
]

def allCosCR64 : List Mathri.Cos.CertifiedCos64CR := [
  Mathri.Cos.F64.CR.Gen.certified,
  Mathri.Cos.F64.CR.GenAcc.certified
]

def allTan64 : List Mathri.Tan.CertifiedTan64 := [
  Mathri.Tan.F64.P0.Gen.certified,
  Mathri.Tan.F64.P2.Gen.certified,
  Mathri.Tan.F64.P10.Gen.certified,
  Mathri.Tan.F64.P27.Gen.certified
]

def allTanCR64 : List Mathri.Tan.CertifiedTan64CR := [
  Mathri.Tan.F64.CR.Gen.certified,
  Mathri.Tan.F64.CR.GenAcc.certified
]

def allTanFull : List Mathri.Tan.CertifiedTanFull := [
  Mathri.Tan.F32.Inst.p0
]

def allTanCR : List Mathri.Tan.CertifiedTanCR := [
  Mathri.Tan.F32.Inst.cr
]

def allExp2f : List Mathri.Exp2.CertifiedExp2f := [
  Mathri.Exp2.F32.Inst.p0,
  Mathri.Exp2.F32.Inst.p1
]

def allExp2fCR : List Mathri.Exp2.CertifiedExp2fCR := [
  Mathri.Exp2.F32.Inst.cr
]

def allExpf : List Mathri.Exp.CertifiedExpf := [
  Mathri.Exp.F32.Inst.p0,
  Mathri.Exp.F32.Inst.p1
]

def allExpfCR : List Mathri.Exp.CertifiedExpfCR := [
  Mathri.Exp.F32.Inst.cr
]

def allLog2f : List Mathri.Log2.CertifiedLog2f := [
  Mathri.Log2.F32.Inst.p0
]

def allLog2fCR : List Mathri.Log2.CertifiedLog2fCR := [
  Mathri.Log2.F32.Inst.cr
]

def allExp2 : List Mathri.Exp2.CertifiedExp2 := [
  Mathri.Exp2.F64.Inst.p0,
  Mathri.Exp2.F64.Inst.p1
]

def allExp2CR : List Mathri.Exp2.CertifiedExp2CR := [
  Mathri.Exp2.F64.Inst.cr
]

def allExp : List Mathri.Exp.CertifiedExp := [
  Mathri.Exp.F64.Inst.p0,
  Mathri.Exp.F64.Inst.p1
]

def allExpCR : List Mathri.Exp.CertifiedExpCR := [
  Mathri.Exp.F64.Inst.cr
]

def allLog2 : List Mathri.Log2.CertifiedLog2 := [
  Mathri.Log2.F64.Inst.p0
]

def allLog2CR : List Mathri.Log2.CertifiedLog2CR := [
  Mathri.Log2.F64.Inst.cr
]

def allPi32 : List Mathri.Pi.CertifiedPi32 := [
  Mathri.Pi.F32.Inst.sinpif_p0,
  Mathri.Pi.F32.Inst.sinpif_p1,
  Mathri.Pi.F32.Inst.sinpif_cr,
  Mathri.Pi.F32.Inst.cospif_p0,
  Mathri.Pi.F32.Inst.cospif_p1,
  Mathri.Pi.F32.Inst.cospif_cr,
  Mathri.Pi.F32.Inst.tanpif_p0,
  Mathri.Pi.F32.Inst.tanpif_p3,
  Mathri.Pi.F32.Inst.tanpif_cr
]

def allPi64 : List Mathri.Pi.CertifiedPi64 := [
  Mathri.Pi.F64.Inst.sinpi_p0,
  Mathri.Pi.F64.Inst.sinpi_p2,
  Mathri.Pi.F64.Inst.sinpi_p9,
  Mathri.Pi.F64.Inst.sinpi_p26,
  Mathri.Pi.F64.Inst.sinpi_cr,
  Mathri.Pi.F64.Inst.cospi_p0,
  Mathri.Pi.F64.Inst.cospi_p2,
  Mathri.Pi.F64.Inst.cospi_p9,
  Mathri.Pi.F64.Inst.cospi_p26,
  Mathri.Pi.F64.Inst.cospi_cr,
  Mathri.Pi.F64.Inst.tanpi_p0,
  Mathri.Pi.F64.Inst.tanpi_p2,
  Mathri.Pi.F64.Inst.tanpi_p10,
  Mathri.Pi.F64.Inst.tanpi_p27,
  Mathri.Pi.F64.Inst.tanpi_cr
]

/-- Every certified function, for the printer and the tests. -/
def fns : List Mathri.IR.Fn1 :=
  all.map (·.fn) ++ allFull.map (·.fn) ++ allCR.map (·.fn) ++ allCos.map (·.fn) ++
    allCosFull.map (·.fn) ++ allCosCR.map (·.fn) ++ allTanFull.map (·.fn) ++ allTanCR.map (·.fn) ++
    allPi32.map (·.fn) ++ allExp2f.map (·.fn) ++ allExp2fCR.map (·.fn) ++ allExpf.map (·.fn) ++
    allExpfCR.map (·.fn) ++ allLog2f.map (·.fn) ++ allLog2fCR.map (·.fn)

/-- Every certified binary64 function. -/
def fns64 : List Mathri.IR.Fn1D :=
  all64.map (·.fn) ++ allCR64.map (·.fn) ++ allCos64.map (·.fn) ++ allCosCR64.map (·.fn) ++
    allTan64.map (·.fn) ++ allTanCR64.map (·.fn) ++ allPi64.map (·.fn) ++
    allExp2.map (·.fn) ++ allExp2CR.map (·.fn) ++ allExp.map (·.fn) ++ allExpCR.map (·.fn) ++
    allLog2.map (·.fn) ++ allLog2CR.map (·.fn)

end Mathri.Registry
