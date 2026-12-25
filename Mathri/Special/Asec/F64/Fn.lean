/-
The binary64 `asec` as a MathriIR program over a faithful `atan2` (`T`), `a = |x|`:

    1 ≤ a < 2^100:   T(√((a - 1)(a + 1)), ±1)
    2^100 ≤ a:       T(a, ±1)

with the sign of `x` on the second argument: `atan2(s, -1) = π - arctan s`. No FMA.
-/
module

public import Mathri.Special.Acsc.F64.Rad

@[expose] public section

namespace Mathri.Special.Asec

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Acsc (rad radIR)

/-- `√(a² - 1)`, `a` itself when it is large. -/
def radL (a : Binary64) : Binary64 := if a < d64 0x4630000000000000 then rad a else a

/-- `asec`. -/
def asecF (T : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if d64 0x3fefffffffffffff < d64 (absW x).toNat then
    T (radL (d64 (absW x).toNat)) (a64Sgn (d64 0x3ff0000000000000) x)
  else d64 0x7ff8000000000000

/-- `asec`. -/
def asecIR (T : Fn2D) : Exp [.f64] .f64 :=
  -- [a, x]
  .let_ "a" (abs64 (v# 0))
  (.ite (.lt64 (.f64 0x3fefffffffffffff) (v# 0))
    (call2 "atan2_nf" T (.ite (.lt64 (v# 0) (.f64 0x4630000000000000)) (radIR (v# 0)) (v# 0))
      (sgn64 (.f64 0x3ff0000000000000) (v# 1)))
    (nan64 (v# 1)))

/-- The program on the kernel `T`. -/
def asecFn (T : Fn2D) (name : String) : Fn1D := ⟨name, asecIR T⟩

theorem asecFn_run (T : Fn2D) (name : String) (x : Binary64) :
    (asecFn T name).run x = asecF T.run x := by
  unfold Fn1D.run asecFn Exp.eval asecIR call2 asecF radL
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Asec
