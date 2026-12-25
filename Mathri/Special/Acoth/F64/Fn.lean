/-
The binary64 `acoth` as a MathriIR program over a faithful `log1p` (`L`), `a = |x|`:

    1 < a < 2^53:   L(2/(a - 1))/2, with a - 1 exact: acoth a = log(1 + 2/(a - 1))/2
    2^53 ≤ a:       1/a

and the sign of `x`. Near `1` the quotient keeps the full relative accuracy of `a - 1`, which `1/a`
would lose. No FMA.
-/
module

public import Mathri.Special.IR.Call1

@[expose] public section

namespace Mathri.Special.Acoth

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `acoth a` for `a > 1`. -/
def acothK (L : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  if a < d64 0x4340000000000000 then
    L (d64 0x4000000000000000 / (a - d64 0x3ff0000000000000)) * d64 0x3fe0000000000000
  else d64 0x3ff0000000000000 / a

/-- `acoth`. -/
def acothF (L : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if d64 0x3ff0000000000000 < d64 (absW x).toNat then a64Sgn (acothK L (d64 (absW x).toNat)) x
  else if bits64 (d64 (absW x).toNat) = 0x3ff0000000000000#64 then a64Sgn (d64 0x7ff0000000000000) x
  else d64 0x7ff8000000000000

/-- `acoth`. -/
def acothIR (L : Fn1D) : Exp [.f64] .f64 :=
  -- [a, x]
  .let_ "a" (abs64 (v# 0))
  (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 0))
    (sgn64 (.ite (.lt64 (v# 0) (.f64 0x4340000000000000))
        (.mul64 (call1 "log1p_nf" L (.div64 (.f64 0x4000000000000000) (.sub64 (v# 0) (.f64 0x3ff0000000000000))))
          (.f64 0x3fe0000000000000))
        (.div64 (.f64 0x3ff0000000000000) (v# 0))) (v# 1))
    (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64))
      (.flag .divByZero (.f64 0) (sgn64 (.ofBits64 (.word 0x7ff0000000000000#64)) (v# 1)))
      (nan64 (v# 1))))

/-- The program on the kernel `L`. -/
def acothFn (L : Fn1D) (name : String) : Fn1D := ⟨name, acothIR L⟩

theorem acothFn_run (L : Fn1D) (name : String) (x : Binary64) :
    (acothFn L name).run x = acothF L.run x := by
  unfold Fn1D.run acothFn Exp.eval acothIR acothF acothK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Special.Acoth
