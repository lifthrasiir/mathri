/-
The certified complex functions, by family. Every program is given for any correctly rounded real
functions (`Reals`): its theorem uses only their promises, so it holds of the program that the public
name `mathri_<func>_cr` runs on each target. `MathriEmitComplex.lean` prints the list.
-/
module

public import Mathri.Complex.Basic
public import Mathri.Complex.Reals
public import Mathri.Complex.Exp.F32.PE0.Fn
public import Mathri.Complex.Exp.F64.PE3.Fn
public import Mathri.Complex.Log.F32.PE0.Fn
public import Mathri.Complex.Log2.F32.PE0.Fn
public import Mathri.Complex.Log10.F32.PE0.Fn
public import Mathri.Complex.Log1p.F32.PE0.Fn
public import Mathri.Complex.Log2p1.F32.PE0.Fn
public import Mathri.Complex.Log10p1.F32.PE0.Fn
public import Mathri.Complex.Sqrt.F32.PE0.Fn
public import Mathri.Complex.Sinh.F32.PE0.Fn
public import Mathri.Complex.Tanh.F32.PE0.Fn
public import Mathri.Complex.Sinh.F64.PE3.Fn
public import Mathri.Complex.Sin.F32.PE0.Fn
public import Mathri.Complex.Tan.F32.PE0.Fn
public import Mathri.Complex.Sin.F64.PE3.Fn
public import Mathri.Complex.Rsqrt.F32.PE0.Fn
public import Mathri.Complex.Sqrt.F64.PE2.Fn
public import Mathri.Complex.Atanh.F32.PE0.Fn
public import Mathri.Complex.Atan.F32.PE0.Fn
public import Mathri.Complex.Atanh.F64.PE4.Fn
public import Mathri.Complex.Atan.F64.PE4.Fn
public import Mathri.Complex.Tanh.F64.PE4.Fn
public import Mathri.Complex.Tan.F64.PE4.Fn
public import Mathri.Complex.Rootn.F32.PE0.Fn
public import Mathri.Complex.Rootn.F64.PE4.Fn
public import Mathri.Complex.Tanpi.F32.PE0.Fn
public import Mathri.Complex.Asin.F32.PE0.Fn
public import Mathri.Complex.Asinh.F32.PE0.Fn
public import Mathri.Complex.Pi.F32.PE0.Fn
public import Mathri.Complex.Log.F64.PE3.Fn
public import Mathri.Complex.Log2.F64.PE3.Fn
public import Mathri.Complex.Log10.F64.PE3.Fn
public import Mathri.Complex.Log1p.F64.PE3.Fn
public import Mathri.Complex.Log2p1.F64.PE3.Fn
public import Mathri.Complex.Log10p1.F64.PE3.Fn
public import Mathri.Complex.Exp2.F32.PE0.Fn
public import Mathri.Complex.Exp10.F32.PE0.Fn
public import Mathri.Complex.Pi.F64.PE4.Fn
public import Mathri.Complex.Rsqrt.F64.PE3.Fn
public import Mathri.Complex.Exp2.F64.PE3.Fn
public import Mathri.Complex.Exp10.F64.PE3.Fn
public import Mathri.Complex.Atanpi.F32.PE0.Fn
public import Mathri.Complex.Atanpi.F64.PE4.Fn
public import Mathri.Complex.Tanpi.F64.PE5.Fn
public import Mathri.Complex.Asin.F64.PE4.Fn
public import Mathri.Complex.Asinh.F64.PE4.Fn
public import Mathri.Complex.Expm1.F32.PN0.Fn
public import Mathri.Complex.Expm1.F64.PN3.Fn
public import Mathri.Complex.Exp2m1.F32.PN0.Fn
public import Mathri.Complex.Exp2m1.F64.PN4.Fn
public import Mathri.Complex.Exp10m1.F32.PN0.Fn
public import Mathri.Complex.Exp10m1.F64.PN4.Fn
public import Mathri.Complex.Pow.F32.PN0K.Fn
public import Mathri.Complex.Pow.F64.PN5K.Fn
public import Mathri.Complex.Powr.F32.PN0K.Fn
public import Mathri.Complex.Powr.F64.PN5K.Fn
public import Mathri.Complex.Pown.F32.PN0K.Fn
public import Mathri.Complex.Pown.F64.PN5K.Fn
public import Mathri.Complex.Compoundn.F32.PN0K.Fn
public import Mathri.Complex.Compoundn.F64.PN5K.Fn
public import Mathri.Complex.Tgamma.F32.PN0K.Fn
public import Mathri.Complex.Tgamma.F64.PN8K.Fn

@[expose] public section

namespace Mathri.Complex

open Mathri.IR

/-- The shape of a complex function: its C signature and how to reach its body. -/
inductive Shape : Type → Type 1 where
  | z32 : Shape Fn2I
  | z64 : Shape Fn2DI
  | zz32 : Shape Fn4I
  | zz64 : Shape Fn4DI
  | zn32 : Shape Fn3NI
  | zn64 : Shape Fn3NDI

/-- A certified complex function. -/
structure Entry where
  {Fn : Type}
  shape : Shape Fn
  F : CFamily Fn
  impl : CImpl F

/-- The certified complex functions, for the real functions `R`. -/
def entries (R : Reals) : List Entry := [
    ⟨.z32, _, Exp.F32.PE0.impl R.exp R.sin R.cos⟩,
    ⟨.z64, _, Exp.F64.PE3.impl R.exp R.sin R.cos⟩,
    ⟨.z32, _, Log.clogfPE0 R.log R.log1p R.atan2⟩,
    ⟨.z32, _, Log2.clog2fPE0 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z32, _, Log10.clog10fPE0 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Log1p.clog1pfPE0 R.log R.log1p R.atan2⟩,
    ⟨.z32, _, Log2p1.clog2p1fPE0 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z32, _, Log10p1.clog10p1fPE0 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Sqrt.F32.PE0.impl R.hypot⟩,
    ⟨.z32, _, Sinh.csinhfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Sinh.ccoshfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Tanh.F32.PE0.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.z64, _, Sinh.csinhImpl R.sinh R.cosh R.sin R.cos R.exp⟩,
    ⟨.z64, _, Sinh.ccoshImpl R.sinh R.cosh R.sin R.cos R.exp⟩,
    ⟨.z32, _, Sin.csinfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Sin.ccosfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Tan.F32.PE0.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.z64, _, Sin.csinImpl R.sinh R.cosh R.sin R.cos R.exp⟩,
    ⟨.z64, _, Sin.ccosImpl R.sinh R.cosh R.sin R.cos R.exp⟩,
    ⟨.z32, _, Rsqrt.F32.PE0.impl R.hypot⟩,
    ⟨.z64, _, Sqrt.F64.PE2.impl R.hypot⟩,
    ⟨.z32, _, Atanh.F32.PE0.impl R.log1p R.atan2⟩,
    ⟨.z32, _, Atan.F32.PE0.impl R.log1p R.atan2⟩,
    ⟨.z64, _, Atanh.F64.PE4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Atan.F64.PE4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Tanh.F64.PE4.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.z64, _, Tan.F64.PE4.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.zn32, _, Rootn.F32.PE0.impl R.hypot R.atan2 R.log R.exp R.sin R.cos⟩,
    ⟨.zn64, _, Rootn.F64.PE4.impl R.hypot R.atan2 R.rootn R.sin R.cos R.rootn_le⟩,
    ⟨.z32, _, Tanpi.F32.PE0.impl R.sinpi R.cospi R.sinh R.cosh R.isSin R.isCos⟩,
    ⟨.z32, _, Asin.F32.PE0.casinfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.PE0.cacosfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.PE0.casinpifImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.PE0.cacospifImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asinh.F32.PE0.casinhfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asinh.F32.PE0.cacoshfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Pi.csinpifImpl R.sinh R.cosh R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Pi.ccospifImpl R.sinh R.cosh R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Log.clogPE3 R.log R.log1p R.atan2⟩,
    ⟨.z64, _, Log2.clog2PE3 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z64, _, Log10.clog10PE3 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z64, _, Log1p.clog1pPE3 R.log R.log1p R.atan2⟩,
    ⟨.z64, _, Log2p1.clog2p1PE3 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z64, _, Log10p1.clog10p1PE3 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Exp2.cexp2fImpl R.exp2 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Exp10.cexp10fImpl R.exp10 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Pi.csinpiImpl R.sinh R.cosh R.sinpi R.cospi R.exp R.isSin R.isCos⟩,
    ⟨.z64, _, Pi.ccospiImpl R.sinh R.cosh R.sinpi R.cospi R.exp R.isSin R.isCos⟩,
    ⟨.z64, _, Rsqrt.F64.PE3.impl R.hypot⟩,
    ⟨.z64, _, Exp2.cexp2Impl R.exp2 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Exp10.cexp10Impl R.exp10 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Atanpi.F32.PE0.impl R.log1p R.atan2⟩,
    ⟨.z64, _, Atanpi.F64.PE4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Tanpi.F64.PE5.impl R.sinpi R.cospi R.sinh R.cosh R.isSin R.isCos⟩,
    ⟨.z64, _, Asin.F64.PE4.casinImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.PE4.cacosImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.PE4.casinpiImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.PE4.cacospiImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asinh.F64.PE4.casinhImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asinh.F64.PE4.cacoshImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Expm1.F32.PN0.impl R.exp R.expm1 R.sin R.cos⟩,
    ⟨.z64, _, Expm1.F64.PN3.impl R.exp R.expm1 R.sin R.cos⟩,
    ⟨.z32, _, Exp2m1.F32.PN0.impl R.exp2 R.exp2m1 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Exp2m1.F64.PN4.impl R.exp2 R.exp2m1 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Exp10m1.F32.PN0.impl R.exp10 R.exp10m1 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Exp10m1.F64.PN4.impl R.exp10 R.exp10m1 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.zz32, _, Pow.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos⟩,
    ⟨.zz64, _, Pow.F64.PN5K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos⟩,
    ⟨.zz32, _, Powr.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos⟩,
    ⟨.zz64, _, Powr.F64.PN5K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos⟩,
    ⟨.zn32, _, Pown.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos⟩,
    ⟨.zn64, _, Pown.F64.PN5K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos⟩,
    ⟨.zn32, _, Compoundn.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos⟩,
    ⟨.zn64, _, Compoundn.F64.PN5K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos⟩,
    ⟨.z32, _, Tgamma.F32.PN0K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos
      R.sinpi R.cospi R.isSin R.isCos R.sinh R.cosh R.tgamma⟩,
    ⟨.z64, _, Tgamma.F64.PN8K.impl R.log R.log1p R.atan2 R.exp R.sin R.cos
      R.sinpi R.cospi R.isSin R.isCos R.sinh R.cosh R.tgamma⟩
  ]

end Mathri.Complex
