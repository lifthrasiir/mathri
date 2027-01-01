/-
The binary64 `asinh` and `atanh` below `2^-8` in the caller's rounding mode with a rounding test (`craOdd`):
`x + l`, `l` the odd polynomial, and the test on `x + l` with a width of `|x³|·2^-48`.
-/
module

public import Mathri.Log.F64.AnyMode.CrFn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats

/-- The word of `2^-8`. -/
def wCraSmall : BitVec 64 := 0x3f70000000000000#64
/-- The word of `2^-48`. -/
def wCraWid : Nat := 0x3cf0000000000000
/-- The word of `1/2`. -/
def wCraHalf : Nat := 0x3fe0000000000000

/-- The coefficients of `(asinh x - x)/x³` and `(atanh x - x)/x³` in `x²`, lowest first. -/
structure CraPoly where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat

/-- `-1/6, 3/40, -5/112, 35/1152`. -/
def craAsinhP : CraPoly :=
  ⟨0xbfc5555555555555, 0x3fb3333333333333, 0xbfa6db6db6db6db7, 0x3f9f1c71c71c71c7⟩

/-- `1/3, 1/5, 1/7, 1/9`. -/
def craAtanhP : CraPoly :=
  ⟨0x3fd5555555555555, 0x3fc999999999999a, 0x3fc2492492492492, 0x3fbc71c71c71c71c⟩

/-! ## The Lean model -/

/-- The odd arm below `2^-8`. -/
noncomputable def craOdd (m : Mode) (C : CraPoly) (x : Binary64) : Binary64 :=
  let v2 := ExecFloat.Binary.mul x x m
  let x3 := ExecFloat.Binary.mul x v2 m
  let p := ExecFloat.Binary.fma v2
    (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v2 (d64 C.c3) (d64 C.c2) m) (d64 C.c1) m)
    (d64 C.c0) m
  lcrTest m x (ExecFloat.Binary.mul x3 p m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x3) &&& 0x7fffffffffffffff#64).toNat)
      (d64 wCraWid) m)

/-! ## The programs -/

/-- The odd arm on `x`. -/
def craOddIR (C : CraPoly) : Exp [.f64] .f64 :=
  .note (.rem "\n|x| < 2^-8: x + x^3*p(x^2), rounding test with a width of |x^3|*2^-48") <|
  .let_ "v2" (.mul64 (v# 0) (v# 0))
  -- [v2, x]
  (.let_ "x3" (.mul64 (v# 1) (v# 0))
  -- [x3, v2, x]
  (.let_ "l" (.mul64 (v# 0) (.fma64 (v# 1)
      (.fma64 (v# 1) (.fma64 (v# 1) (.f64 C.c3) (.f64 C.c2)) (.f64 C.c1)) (.f64 C.c0)))
  -- [l, x3, v2, x]
  (.let_ "e" (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
      (.f64 wCraWid))
  -- [e, l, x3, v2, x]
  (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1)
      (.ofBits64 (.word 0x7ff8000000000000#64))))))))

theorem craOddIR_evalM (C : CraPoly) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (craOddIR C).evalM m pool (.cons x .nil) = craOdd m C x := by
  unfold craOddIR craOdd lcrTest
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Asinh
