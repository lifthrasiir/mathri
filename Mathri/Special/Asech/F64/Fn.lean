/-
The binary64 `asech` as a MathriIR program over a faithful `arsinh` (`A`), on `0 < x < 1`:

    x < 2^-1000:   A(1/(2^100·x)) + 100·log 2   (`1/x` could overflow; as `acsch`)
    2^-1000 ≤ x:   A(√((1 - x)(1 + x))/x)

since `arcosh(1/x) = arsinh(√(1/x² - 1))`. Near `1` the factor `1 - x` keeps its full relative
accuracy, which `1/x` would lose. No FMA.
-/
module

public import Mathri.Special.Acsch.F64.Big

@[expose] public section

namespace Mathri.Special.Asech

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Acsch (bigK bigIR)

/-- `√((1 - x)(1 + x))/x`. -/
def asechArg (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt ((d64 0x3ff0000000000000 - x) * (d64 0x3ff0000000000000 + x)) / x

/-- `asech`. -/
def asechF (A : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if d64 0 < x then
    if x < d64 0x3ff0000000000000 then
      if x < d64 0x0170000000000000 then bigK A x else A (asechArg x)
    else if bits64 x = 0x3ff0000000000000#64 then d64 0 else d64 0x7ff8000000000000
  else if bits64 (d64 (absW x).toNat) = 0#64 then d64 0x7ff0000000000000
  else d64 0x7ff8000000000000

/-- `asech`. -/
def asechIR (A : Fn1D) : Exp [.f64] .f64 :=
  .ite (.lt64 (.f64 0) (v# 0))
    (.ite (.lt64 (v# 0) (.f64 0x3ff0000000000000))
      (.ite (.lt64 (v# 0) (.f64 0x0170000000000000)) (bigIR A)
        (call1 "asinh_nf" A (.div64 (.sqrt64 (.mul64 (.sub64 (.f64 0x3ff0000000000000) (v# 0))
          (.add64 (.f64 0x3ff0000000000000) (v# 0)))) (v# 0))))
      (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.f64 0) (nan64 (v# 0))))
    (.ite (.eq (.bits64 (abs64 (v# 0))) (.word 0#64))
      (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64))) (nan64 (v# 0)))

/-- The program on the kernel `A`. -/
def asechFn (A : Fn1D) (name : String) : Fn1D := ⟨name, asechIR A⟩

theorem asechFn_run (A : Fn1D) (name : String) (x : Binary64) :
    (asechFn A name).run x = asechF A.run x := by
  unfold Fn1D.run asechFn Exp.eval asechIR abs64 asechF asechArg
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Asech
