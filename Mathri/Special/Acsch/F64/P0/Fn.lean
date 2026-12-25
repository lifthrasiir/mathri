/-
The faithful binary64 `acsch` as a MathriIR program, on the FMA-free logarithm of `asinh_p0`
(`lnPN W X c`, `log X + c` rounded once), `a = |x|`:

    0 < a < 2^-1000:     log X + C              X = 1/(2^56·a), C = 57·log 2
    2^-1000 ≤ a < 2^26:  log X + (c + e)        (X, c) the arguments of asinh t, t = 1/a rounded
    2^26 ≤ a:            1/a

and the sign of `x`. `e = (1 - t·a)/√(1 + a²)` is the first-order term of `asinh(1/a) - asinh t`
(`Mathri.Real.arsinh_recip`), its residual `1 - t·a` exact by Dekker's product; below `2^-400`, where it
is negligible and the product could underflow, `e = 0`. No FMA.
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Asinh.F64.P0.NoFma.Fn

@[expose] public section

namespace Mathri.Special.Acsch.P0

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Asinh FloatLib.Floats

/-- `(1 - t·a)/√(1 + a²)`, or `0` below `2^-400`. -/
def corr (t a : Binary64) : Binary64 :=
  if a < d64 0x26f0000000000000 then d64 0
  else resN true t a (d64 0x3ff0000000000000) /
    ExecFloat.Binary.sqrt (d64 0x3ff0000000000000 + a * a)

/-- `acsch a` for `a > 0`. -/
def acschK (W : L64Words) (a : Binary64) : Binary64 :=
  if a < d64 0x4190000000000000 then
    if a < d64 0x0170000000000000 then
      lnPN W (d64 0x3ff0000000000000 / (a * d64 0x4370000000000000)) (d64 0x4043c133ab16db99)
    else lnPN W (asArgCR true (d64 0x3ff0000000000000 / a)).2
      ((asArgCR true (d64 0x3ff0000000000000 / a)).1 + corr (d64 0x3ff0000000000000 / a) a)
  else d64 0x3ff0000000000000 / a

/-- `acsch`. -/
def acschF (W : L64Words) (x : Binary64) : Binary64 :=
  if d64 0 < d64 (absW x).toNat then a64Sgn (acschK W (d64 (absW x).toNat)) x
  else if bits64 (d64 (absW x).toNat) = 0#64 then a64Sgn (d64 0x7ff0000000000000) x
  else d64 0x7ff8000000000000

/-- `corr`, on `[t, a, …]`. -/
def corrIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .ite (.lt64 (v# 1) (.f64 0x26f0000000000000)) (.f64 0)
    (.div64 (resNIR true (v# 0) (v# 1) (.f64 0x3ff0000000000000))
      (.sqrt64 (.add64 (.f64 0x3ff0000000000000) (.mul64 (v# 1) (v# 1)))))

theorem corrIR_eval (pool : Nat → Binary32) {Γ : List Ty} (t a : Binary64) (ρ : Env Γ) :
    corrIR.evalP pool (.cons t (.cons a ρ)) = corr t a := by
  unfold corrIR corr
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, resNIR_eval]

/-- `acschK`, on `[a, …]`. -/
def acschKIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .ite (.lt64 (v# 0) (.f64 0x4190000000000000))
    (.ite (.lt64 (v# 0) (.f64 0x0170000000000000))
      (.let_ "" (.f64 0x4043c133ab16db99)
        (.let_ "" (.div64 (.f64 0x3ff0000000000000) (.mul64 (v# 1) (.f64 0x4370000000000000)))
          (lnPNIR W)))
      -- [t, a, …], [e, t, a, …], [t, e, t, a, …], [X, c, t, e, t, a, …]
      (.let_ "t" (.div64 (.f64 0x3ff0000000000000) (v# 0))
      (.let_ "" corrIR
      (.let_ "" (v# 1)
      (.unpack (asArgCRIR true)
      -- [c + e, X, …], [X, c + e, X, …]
      (.let_ "" (.add64 (v# 1) (v# 3))
      (.let_ "" (v# 1) (lnPNIR W))))))))
    (.div64 (.f64 0x3ff0000000000000) (v# 0))

theorem acschKIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (acschKIR W).evalP pool (.cons a ρ) = acschK W a := by
  unfold acschKIR acschK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, lnPNIR_eval, corrIR_eval, asArgCRIR_eval,
    Env.pushT, List.reverseAux]

/-- `acsch`. -/
def acschIR (W : L64Words) : Exp [.f64] .f64 :=
  -- [a, x]
  .let_ "a" (abs64 (v# 0))
  (.ite (.lt64 (.f64 0) (v# 0))
    (sgn64 (acschKIR W) (v# 1))
    (.ite (.eq (.bits64 (v# 0)) (.word 0#64))
      (.flag .divByZero (.f64 0) (sgn64 (.ofBits64 (.word 0x7ff0000000000000#64)) (v# 1)))
      (nan64 (v# 1))))

/-- The program on the data `W`. -/
def acschFn (W : L64Words) (name : String) : Fn1D := ⟨name, acschIR W⟩

theorem acschFn_run (W : L64Words) (name : String) (x : Binary64) :
    (acschFn W name).run x = acschF W x := by
  unfold Fn1D.run acschFn Exp.eval acschIR sgn64 acschF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, acschKIR_eval]
  rfl

end Mathri.Special.Acsch.P0
