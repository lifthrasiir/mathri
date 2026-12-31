/-
`mathri_ndtri_p3` outside round-to-nearest: `Φ⁻¹` on the kernels of `erfc⁻¹` of every mode
(`Mathri.Special.Erfinv.F64.AnyMode`), times `±√2`. No FMA.
-/
module

public import Mathri.Special.Erfinv.F64.AnyMode.Prog
public import Mathri.Special.Ndtri.F64.P3.Gen

@[expose] public section

namespace Mathri.Special.Ndtri.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Erfinv.F64.AnyMode FloatLib.Floats
open Mathri.Special.Ndtri.F64.P3.Gen (wR2 wMR2)
open Mathri.Special.Erfcinv.F64.P2.Gen (wTwo)

/-- `√2·erf⁻¹ t`, `|t| ≤ 1/2`, in `[t]`. -/
def midBody (Z : List ℕ) : Exp [.f64] .f64 :=
  .let_ "a" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
    (.ite (.eq (v# 0) (.word 0#64)) (.f64 0) (.mul64 (.f64 wR2) (cenWIR Z (v# 1))))

def midIR (Z : List ℕ) : Exp [.u64, .f64] .f64 :=
  .call (ps := [.f64]) "ndtri_center" .dontCare (midBody Z)
    (.tcons (.sub64 (.mul64 (.f64 wTwo) (v# 1)) (.f64 wOne64)) .tnil)

/-- Both tails in one call: `±√2·erfc⁻¹` of `2x` or of `2 - 2x`, on `[w, x]`. -/
def tailsIR (T : List (BitVec 64)) : Exp [.u64, .f64] .f64 :=
  .note (.rem "Phi^-1 x is -sqrt2 erfc^-1 (2x) below 1/4 and sqrt2 erfc^-1 (2 - 2x) above 3/4.")
    (.mul64
      (.ite (.ult (v# 0) (.word 0x3fd0000000000000#64)) (.f64 wMR2) (.f64 wR2))
      (tailAllIR T (.ite (.ult (v# 0) (.word 0x3fd0000000000000#64)) (.mul64 (.f64 wTwo) (v# 1))
        (.sub64 (.f64 wTwo) (.mul64 (.f64 wTwo) (v# 1))))))

/-- `0`, `1`, `-0` and the arguments off the domain, on `[w, x]`. -/
def endsIR : Exp [.u64, .f64] .f64 :=
  .ite (.eq (v# 0) (.word 0#64))
    (.flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64)))
    (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64))
      (.flag .divByZero (.sub64 (v# 1) (v# 1)) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (.ite (.eq (v# 0) (.word wSgn64))
        (.flag .divByZero (v# 1) (.ofBits64 (.word 0xfff0000000000000#64))) (nanIR (v# 1))))

def body (T : List (BitVec 64)) (Z : List ℕ) : Exp [.f64] .f64 :=
  .let_ "w" (.bits64 (v# 0)) <|
  .ite (.ult (.isub (v# 0) (.word 0x3fd0000000000000#64)) (.word 0x0018000000000001#64)) (midIR Z) <|
  .ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x3fefffffffffffff#64)) (tailsIR T) endsIR

def ndFn : Fn1D := ⟨"mathri_ndtri_p3_any", body Erfinv.F64.Data.T Erfinv.F64.Data.Z⟩

end Mathri.Special.Ndtri.F64.AnyMode
