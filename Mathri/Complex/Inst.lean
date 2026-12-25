/-
The real functions of the complex ones (`Mathri.Complex.Reals`) with hardware FMA: the correctly
rounded programs behind the public names `mathri_<func>_cr`. (Without FMA the names run other
certified programs, of the same promises: `Mathri.Registry`.)
-/
module

public import Mathri.Complex.Reals
public import Mathri.Exp.F64.CR.Gen
public import Mathri.Exp2.F64.CR.Gen
public import Mathri.Exp10.F64.CR.Gen
public import Mathri.Expm1.F64.CR.Gen
public import Mathri.Exp2m1.F64.CR.Gen
public import Mathri.Exp10m1.F64.CR.Gen
public import Mathri.Sin.F64.CR.Gen
public import Mathri.Cos.F64.CR.Gen
public import Mathri.Sinh.F64.CR.GenSinh
public import Mathri.Sinh.F64.CR.GenCosh
public import Mathri.Log.F64.CR.Gen
public import Mathri.Log1p.F64.CR.Gen
public import Mathri.Log2.F64.CR.Gen
public import Mathri.Log2p1.F64.CR.Gen
public import Mathri.Log10.F64.CR.Gen
public import Mathri.Log10p1.F64.CR.Gen
public import Mathri.Atan2.F64.CR.ZInst
public import Mathri.Hypot.F64.CR.Gen
public import Mathri.Asinh.F64.CR.Gen
public import Mathri.Tgamma.F64.CR.Gen
public import Mathri.Pi.F64.RowInst
public import Mathri.Rootn.F64.FsInst

@[expose] public section

namespace Mathri.Complex

open Mathri.IR

/-- What runs for `tgammaFn`: its name, and a body without a `fail` node, as the program's has none
(`Mathri.Emit.Lower` asks). -/
def tgammaName : IR.Fn1D := ⟨"mathri_tgamma_cr", v# 0⟩

/-- The program of `mathri_tgamma_cr`. The printer of the complex functions (`MathriEmitComplex`) calls it
by its name (`Mathri.Emit.publicCR?`) and never looks into its body, which Lean's interpreter takes many
minutes to build: `tgammaName` stands for it at run time. The theorems are about this definition. -/
@[implemented_by tgammaName]
def tgammaFn : IR.Fn1D := _root_.Mathri.Tgamma.F64.CR.Gen.cr.fn

theorem tgammaFn_name : tgammaFn.name = tgammaName.name := rfl

def reals : Reals where
  exp := Exp.F64.CR.Gen.certified
  exp2 := _root_.Mathri.Exp2.F64.CR.Gen.certified
  exp10 := _root_.Mathri.Exp10.F64.CR.Gen.cr
  expm1 := _root_.Mathri.Expm1.F64.CR.Gen.certified
  exp2m1 := _root_.Mathri.Exp2m1.F64.CR.Gen.certified
  exp10m1 := _root_.Mathri.Exp10m1.F64.CR.Gen.cr
  sin := Sin.F64.CR.Gen.certified
  cos := Cos.F64.CR.Gen.certified
  sinh := Sinh.F64.CR.GenSinh.certified
  cosh := Sinh.F64.CR.GenCosh.certified
  log := Log.F64.CR.Gen.cr
  log1p := Log1p.F64.CR.Gen.cr
  log2 := Log2.F64.CR.Gen.cr
  log2p1 := Log2p1.F64.CR.Gen.cr
  log10 := Log10.F64.CR.Gen.cr
  log10p1 := Log10p1.F64.CR.Gen.cr
  atan2 := Atan2.F64.CR.ZInst.atan2_cr
  hypot := Hypot.F64.CR.Gen.certified
  asinh := Asinh.F64.CR.Gen.asinh_cr
  tgamma :=
    { fn := tgammaFn
      theorem_ := "Mathri.Tgamma.F64.CR.Gen.cr"
      sound := _root_.Mathri.Tgamma.F64.CR.Gen.cr.sound
      noFail := _root_.Mathri.Tgamma.F64.CR.Gen.cr.noFail }
  sinpi := _root_.Mathri.Pi.F64.RowInst.sinpi_cr
  cospi := _root_.Mathri.Pi.F64.RowInst.cospi_cr
  rootn := _root_.Mathri.Rootn.F64.FsInst.rootn_p0
  isSin := ⟨rfl, rfl⟩
  isCos := ⟨rfl, rfl⟩
  rootn_le := by decide

end Mathri.Complex
