/-
The certified complex functions, by family. Every program is given for any correctly rounded real
functions (`Reals`): its theorem uses only their promises, so it holds of the program that the public
name `mathri_<func>_cr` runs on each target. `MathriEmitComplex.lean` prints the list.
-/
module

public import Mathri.Complex.Basic
public import Mathri.Complex.Reals
public import Mathri.Complex.Exp.F32.P0.Fn
public import Mathri.Complex.Exp.F64.P3.Fn
public import Mathri.Complex.Log.F32.P0.Fn
public import Mathri.Complex.Log2.F32.P0.Fn
public import Mathri.Complex.Log10.F32.P0.Fn
public import Mathri.Complex.Log1p.F32.P0.Fn
public import Mathri.Complex.Log2p1.F32.P0.Fn
public import Mathri.Complex.Log10p1.F32.P0.Fn
public import Mathri.Complex.Sqrt.F32.P0.Fn
public import Mathri.Complex.Sinh.F32.P0.Fn
public import Mathri.Complex.Tanh.F32.P0.Fn
public import Mathri.Complex.Sinh.F64.P3.Fn
public import Mathri.Complex.Sin.F32.P0.Fn
public import Mathri.Complex.Tan.F32.P0.Fn
public import Mathri.Complex.Sin.F64.P3.Fn
public import Mathri.Complex.Rsqrt.F32.P0.Fn
public import Mathri.Complex.Sqrt.F64.P2.Fn
public import Mathri.Complex.Atanh.F32.P0.Fn
public import Mathri.Complex.Atan.F32.P0.Fn
public import Mathri.Complex.Atanh.F64.P4.Fn
public import Mathri.Complex.Atan.F64.P4.Fn
public import Mathri.Complex.Tanh.F64.P4.Fn
public import Mathri.Complex.Tan.F64.P4.Fn
public import Mathri.Complex.Rootn.F32.P0.Fn
public import Mathri.Complex.Rootn.F64.P4.Fn
public import Mathri.Complex.Tanpi.F32.P0.Fn
public import Mathri.Complex.Asin.F32.P0.Fn
public import Mathri.Complex.Asinh.F32.P0.Fn
public import Mathri.Complex.Pi.F32.P0.Fn
public import Mathri.Complex.Log.F64.P3.Fn
public import Mathri.Complex.Log2.F64.P3.Fn
public import Mathri.Complex.Log10.F64.P3.Fn
public import Mathri.Complex.Log1p.F64.P3.Fn
public import Mathri.Complex.Log2p1.F64.P3.Fn
public import Mathri.Complex.Log10p1.F64.P3.Fn
public import Mathri.Complex.Exp2.F32.P0.Fn
public import Mathri.Complex.Exp10.F32.P0.Fn
public import Mathri.Complex.Pi.F64.P4.Fn
public import Mathri.Complex.Rsqrt.F64.P3.Fn
public import Mathri.Complex.Exp2.F64.P3.Fn
public import Mathri.Complex.Exp10.F64.P3.Fn
public import Mathri.Complex.Atanpi.F32.P0.Fn
public import Mathri.Complex.Atanpi.F64.P4.Fn
public import Mathri.Complex.Tanpi.F64.P5.Fn
public import Mathri.Complex.Asin.F64.P4.Fn
public import Mathri.Complex.Asinh.F64.P4.Fn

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
    ⟨.z32, _, Exp.F32.P0.impl R.exp R.sin R.cos⟩,
    ⟨.z64, _, Exp.F64.P3.impl R.exp R.sin R.cos⟩,
    ⟨.z32, _, Log.clogfP0 R.log R.log1p R.atan2⟩,
    ⟨.z32, _, Log2.clog2fP0 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z32, _, Log10.clog10fP0 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Log1p.clog1pfP0 R.log R.log1p R.atan2⟩,
    ⟨.z32, _, Log2p1.clog2p1fP0 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z32, _, Log10p1.clog10p1fP0 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Sqrt.F32.P0.impl R.hypot⟩,
    ⟨.z32, _, Sinh.csinhfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Sinh.ccoshfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Tanh.F32.P0.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.z64, _, Sinh.csinhImpl R.sinh R.cosh R.sin R.cos R.exp⟩,
    ⟨.z64, _, Sinh.ccoshImpl R.sinh R.cosh R.sin R.cos R.exp⟩,
    ⟨.z32, _, Sin.csinfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Sin.ccosfImpl R.sinh R.cosh R.sin R.cos⟩,
    ⟨.z32, _, Tan.F32.P0.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.z64, _, Sin.csinImpl R.sinh R.cosh R.sin R.cos R.exp⟩,
    ⟨.z64, _, Sin.ccosImpl R.sinh R.cosh R.sin R.cos R.exp⟩,
    ⟨.z32, _, Rsqrt.F32.P0.impl R.hypot⟩,
    ⟨.z64, _, Sqrt.F64.P2.impl R.hypot⟩,
    ⟨.z32, _, Atanh.F32.P0.impl R.log1p R.atan2⟩,
    ⟨.z32, _, Atan.F32.P0.impl R.log1p R.atan2⟩,
    ⟨.z64, _, Atanh.F64.P4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Atan.F64.P4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Tanh.F64.P4.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.z64, _, Tan.F64.P4.impl R.sin R.cos R.sinh R.cosh⟩,
    ⟨.zn32, _, Rootn.F32.P0.impl R.hypot R.atan2 R.log R.exp R.sin R.cos⟩,
    ⟨.zn64, _, Rootn.F64.P4.impl R.hypot R.atan2 R.rootn R.sin R.cos R.rootn_le⟩,
    ⟨.z32, _, Tanpi.F32.P0.impl R.sinpi R.cospi R.sinh R.cosh R.isSin R.isCos⟩,
    ⟨.z32, _, Asin.F32.P0.casinfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.P0.cacosfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.P0.casinpifImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asin.F32.P0.cacospifImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asinh.F32.P0.casinhfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Asinh.F32.P0.cacoshfImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z32, _, Pi.csinpifImpl R.sinh R.cosh R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Pi.ccospifImpl R.sinh R.cosh R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Log.clogP3 R.log R.log1p R.atan2⟩,
    ⟨.z64, _, Log2.clog2P3 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z64, _, Log10.clog10P3 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z64, _, Log1p.clog1pP3 R.log R.log1p R.atan2⟩,
    ⟨.z64, _, Log2p1.clog2p1P3 R.log2 R.log2p1 R.atan2⟩,
    ⟨.z64, _, Log10p1.clog10p1P3 R.log10 R.log10p1 R.atan2⟩,
    ⟨.z32, _, Exp2.cexp2fImpl R.exp2 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Exp10.cexp10fImpl R.exp10 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Pi.csinpiImpl R.sinh R.cosh R.sinpi R.cospi R.exp R.isSin R.isCos⟩,
    ⟨.z64, _, Pi.ccospiImpl R.sinh R.cosh R.sinpi R.cospi R.exp R.isSin R.isCos⟩,
    ⟨.z64, _, Rsqrt.F64.P3.impl R.hypot⟩,
    ⟨.z64, _, Exp2.cexp2Impl R.exp2 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z64, _, Exp10.cexp10Impl R.exp10 R.sinpi R.cospi R.isSin R.isCos⟩,
    ⟨.z32, _, Atanpi.F32.P0.impl R.log1p R.atan2⟩,
    ⟨.z64, _, Atanpi.F64.P4.impl R.log1p R.atan2 R.log R.hypot⟩,
    ⟨.z64, _, Tanpi.F64.P5.impl R.sinpi R.cospi R.sinh R.cosh R.isSin R.isCos⟩,
    ⟨.z64, _, Asin.F64.P4.casinImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.P4.cacosImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.P4.casinpiImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asin.F64.P4.cacospiImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asinh.F64.P4.casinhImpl R.hypot R.atan2 R.asinh⟩,
    ⟨.z64, _, Asinh.F64.P4.cacoshImpl R.hypot R.atan2 R.asinh⟩
  ]

end Mathri.Complex
