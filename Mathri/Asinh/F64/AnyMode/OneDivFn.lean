/-
The binary64 `asinh`, `acosh` and `atanh` in the caller's rounding mode with FMA and one division, as
MathriIR programs: the arguments of `Mathri.Asinh.F64.AnyMode.OneDiv` and the endings of `OneDivLog`.

* `odAsFn`, `odAcFn`, `odAtFn`: faithful, for every `_pN`, on `|x| < 2^1022` (`|x| < 1` for `atanh`);
* `odAsCrFn`, `odAcCrFn`, `odAtCrFn`: NaN or the result rounded in the mode, for `_cr`, on
  `2^-1020 ≤ |x| < 2^1022` (`1 + 2^-16 ≤ x` for `acosh`, `|x| < 1` for `atanh`).

`atanh` takes `(1 + x)/(1 - x)` with the sign of `x`, and halves the logarithm, which has it too.
-/
module

public import Mathri.Asinh.F64.AnyMode.OneDivLog
public import Mathri.Asinh.F64.AnyMode.CrFn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats

/-- `|x| < b`, by the word. -/
def odLt {Γ : List Ty} (b : BitVec 64) (x : Exp Γ .f64) : Exp Γ .bool :=
  .ult (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word b)

/-- The word of `2^-26`. -/
def wOd26 : BitVec 64 := 0x3e50000000000000#64
/-- The word of `2^1022`. -/
def wOdBig : BitVec 64 := 0x7fd0000000000000#64
/-- The words of `-2^-60` and `2^-60`. -/
def wOdNeg : Nat := 0xbc30000000000000
def wOdPos : Nat := 0x3c30000000000000

/-! ## The faithful programs -/

/-- `asinh`. -/
def odAsFn (name : String) : Fn1D :=
  ⟨name, .note (.rem "For |x| < 2^1022, in the current rounding mode.") <|
    .ite (odLt wOd26 (v# 0)) (.flag .underflow (v# 0) (v# 0))
      (sgnIR (.let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
        (.unpack (names := ["T", "X"]) asXIR odBiasIR)) (v# 0))⟩

/-- `acosh`. -/
def odAcFn (name : String) : Fn1D :=
  ⟨name, .note (.rem "For |x| < 2^1022, in the current rounding mode: NaN below 1, +0 at 1.") <|
    .ite (.expect (.ult (.isub (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
        (.word 0x3fdfffffffffffff#64)) true)
      (.unpack (names := ["T", "X"]) acXIR odBiasIR)
      (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.f64 0)
        (.flag .invalid (v# 0) (.ofBits64 (.word 0x7ff8000000000000#64))))⟩

/-- `atanh`. -/
def odAtFn (name : String) : Fn1D :=
  ⟨name, .note (.rem "For |x| < 1, in the current rounding mode.") <|
    .ite (odLt wOd26 (v# 0)) (.flag .underflow (v# 0) (v# 0))
      (.mul64 (.unpack (names := ["T", "X"]) atXIR odFixIR) (.f64 wHalfFs))⟩

/-! ## The programs with a rounding test -/

/-- Below `2^-8`: `x + c·x` below `2^-40`, the odd polynomial from there on. -/
def odSmallIR (c : Nat) (C : CraPoly) : Exp [.f64] .f64 :=
  .ite (.expect (odLt 0x3d70000000000000#64 (v# 0)) true)
    (.note (.rem "|x| < 2^-40: the result lies between x and its neighbour on this side") <|
     .fma64 (v# 0) (.f64 c) (v# 0))
    (craOddIR C)

/-- `asinh`. -/
def odAsCrFn (name : String) : Fn1D :=
  ⟨name, .note (.rem "For 2^-1020 <= |x| < 2^1022, in the current rounding mode.") <|
    .ite (odLt wCraSmall (v# 0)) (odSmallIR wOdNeg craAsinhP)
      (.let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
        (.unpack (names := ["T", "X"]) asXIR odTestIR))⟩

/-- `acosh`. -/
def odAcCrFn (name : String) : Fn1D :=
  ⟨name, .note (.rem "For 1 + 2^-16 <= x < 2^1022, in the current rounding mode.") <|
    .ite (.expect (.ult (.bits64 (v# 0)) (.word 0x8000000000000000#64)) true)
      (.unpack (names := ["T", "X"]) acXIR odTestPIR)
      (.ofBits64 (.word 0x7ff8000000000000#64))⟩

/-- `atanh`. -/
def odAtCrFn (name : String) : Fn1D :=
  ⟨name, .note (.rem "For 2^-1020 <= |x| < 1, in the current rounding mode.") <|
    .ite (odLt wCraSmall (v# 0)) (odSmallIR wOdPos craAtanhP)
      (.mul64 (.unpack (names := ["T", "X"]) atXIR odTestPIR) (.f64 wCraHalf))⟩

end Mathri.Asinh
