/-
The binary64 `acsc` as a MathriIR program over a faithful `atan2` (`T`), `a = |x|`:

    1 ≤ a < 2^27:   T(1, √((a - 1)(a + 1)))
    2^27 ≤ a:       1/a

and the sign of `x`. No FMA.
-/
module

public import Mathri.Special.Acsc.F64.Rad

@[expose] public section

namespace Mathri.Special.Acsc

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `acsc a` for `a ≥ 1`. -/
def acscK (T : Binary64 → Binary64 → Binary64) (a : Binary64) : Binary64 :=
  if a < d64 0x41a0000000000000 then T (d64 0x3ff0000000000000) (rad a)
  else d64 0x3ff0000000000000 / a

/-- `acsc`. -/
def acscF (T : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if d64 0x3fefffffffffffff < d64 (absW x).toNat then a64Sgn (acscK T (d64 (absW x).toNat)) x
  else d64 0x7ff8000000000000

/-- `acsc`. -/
def acscIR (T : Fn2D) : Exp [.f64] .f64 :=
  -- [a, x]
  .let_ "a" (abs64 (v# 0))
  (.ite (.lt64 (.f64 0x3fefffffffffffff) (v# 0))
    (sgn64 (.ite (.lt64 (v# 0) (.f64 0x41a0000000000000))
        (call2 "atan2_nf" T (.f64 0x3ff0000000000000) (radIR (v# 0)))
        (.div64 (.f64 0x3ff0000000000000) (v# 0))) (v# 1))
    (nan64 (v# 1)))

/-- The program on the kernel `T`. -/
def acscFn (T : Fn2D) (name : String) : Fn1D := ⟨name, acscIR T⟩

theorem acscFn_run (T : Fn2D) (name : String) (x : Binary64) :
    (acscFn T name).run x = acscF T.run x := by
  unfold Fn1D.run acscFn Exp.eval acscIR acscF acscK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Acsc
