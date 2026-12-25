/-
The binary64 `acsch` as a MathriIR program over a faithful `arsinh` (`A`), `a = |x|`:

    0 < a < 2^-1000:     A(1/(2^100·a)) + 100·log 2   (`1/a` could overflow)
    2^-1000 ≤ a < 2^27:  A(1/a)
    2^27 ≤ a:            1/a

and the sign of `x`. No FMA.
-/
module

public import Mathri.Special.Acsch.F64.Big

@[expose] public section

namespace Mathri.Special.Acsch

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `acsch a` for `a > 0`. -/
def acschK (A : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  if a < d64 0x41a0000000000000 then
    if a < d64 0x0170000000000000 then bigK A a else A (d64 0x3ff0000000000000 / a)
  else d64 0x3ff0000000000000 / a

/-- `acsch`. -/
def acschF (A : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if d64 0 < d64 (absW x).toNat then a64Sgn (acschK A (d64 (absW x).toNat)) x
  else if bits64 (d64 (absW x).toNat) = 0#64 then a64Sgn (d64 0x7ff0000000000000) x
  else d64 0x7ff8000000000000

/-- `acsch`. -/
def acschIR (A : Fn1D) : Exp [.f64] .f64 :=
  -- [a, x]
  .let_ "a" (abs64 (v# 0))
  (.ite (.lt64 (.f64 0) (v# 0))
    (sgn64 (.ite (.lt64 (v# 0) (.f64 0x41a0000000000000))
        (.ite (.lt64 (v# 0) (.f64 0x0170000000000000)) (bigIR A)
          (call1 "asinh_nf" A (.div64 (.f64 0x3ff0000000000000) (v# 0))))
        (.div64 (.f64 0x3ff0000000000000) (v# 0))) (v# 1))
    (.ite (.eq (.bits64 (v# 0)) (.word 0#64))
      (.flag .divByZero (.f64 0) (sgn64 (.ofBits64 (.word 0x7ff0000000000000#64)) (v# 1)))
      (nan64 (v# 1))))

/-- The program on the kernel `A`. -/
def acschFn (A : Fn1D) (name : String) : Fn1D := ⟨name, acschIR A⟩

theorem acschFn_run (A : Fn1D) (name : String) (x : Binary64) :
    (acschFn A name).run x = acschF A.run x := by
  unfold Fn1D.run acschFn Exp.eval acschIR acschF acschK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Acsch
