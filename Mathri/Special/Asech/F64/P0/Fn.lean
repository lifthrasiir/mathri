/-
The faithful binary64 `asech` as a MathriIR program, on the FMA-free logarithm of `asinh_p0`
(`lnPN W X c`, `log X + c` rounded once): `asech x = log((1 + s)/x)`, `s = √(1 - x²)`. For `0 < x < 1`:

    x < 2^-1000:  log X + C     X = 1/(2^56·x), C = 57·log 2   (as acsch)
    2^-1000 ≤ x:  log X + c

    (A, B) = x < 1/2 ? (1, x) : (2(1 - x), 1 - x)      1 - x² = A - B², exactly
    p  = B·B                 pl = B² - p              exact (Dekker)
    s  = √(A - p)
    g  = s·s                 gl = s² - g              exact
    sl = (((A - g) - p) - (pl + gl))/(s + s)          s + sl ≈ √(1 - x²)
    n  = 1 + s               nl = s - (n - 1)         exact
    X  = n/x
    c  = ((n - X·x) + (nl + sl))/n                     n - X·x rounded once, or 0 below 2^-400

No FMA.
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Asinh.F64.P0.NoFma.Fn

@[expose] public section

namespace Mathri.Special.Asech.P0

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Asinh FloatLib.Floats

/-- `(A, B)` with `A - B² = 1 - x²`. -/
def split (x : Binary64) : Binary64 × Binary64 :=
  if x < d64 0x3fe0000000000000 then (d64 0x3ff0000000000000, x)
  else ((d64 0x3ff0000000000000 - x) + (d64 0x3ff0000000000000 - x), d64 0x3ff0000000000000 - x)

/-- `√(A - B²)` as `(s, sl)`. -/
def rootDD (A B : Binary64) : Binary64 × Binary64 :=
  let s := ExecFloat.Binary.sqrt (A - B * B)
  (s, (((A - s * s) - B * B) - (fmsN true B B (B * B) + fmsN true s s (s * s))) / (s + s))

/-- The arguments `(X, c)` of `lnPN`, from `(s, sl)`. -/
def quot (x s sl : Binary64) : Binary64 × Binary64 :=
  let n := d64 0x3ff0000000000000 + s
  let X := n / x
  (X, ((if x < d64 0x26f0000000000000 then d64 0 else resN true X x n) +
    ((s - (n - d64 0x3ff0000000000000)) + sl)) / n)

/-- `asech x` for `0 < x < 1`. -/
def asechK (W : L64Words) (x : Binary64) : Binary64 :=
  if x < d64 0x0170000000000000 then
    lnPN W (d64 0x3ff0000000000000 / (x * d64 0x4370000000000000)) (d64 0x4043c133ab16db99)
  else
    let r := rootDD (split x).1 (split x).2
    let q := quot x r.1 r.2
    lnPN W q.1 q.2

/-- `asech`. -/
def asechF (W : L64Words) (x : Binary64) : Binary64 :=
  if d64 0 < x then
    if x < d64 0x3ff0000000000000 then asechK W x
    else if bits64 x = 0x3ff0000000000000#64 then d64 0 else d64 0x7ff8000000000000
  else if bits64 (d64 (absW x).toNat) = 0#64 then d64 0x7ff0000000000000
  else d64 0x7ff8000000000000

/-- `rootDD`, on `[B, A, …]`: `(s, sl)`. -/
def rootIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [p, B, A], [s, p, B, A], [g, s, p, B, A]
  .let_ "p" (.mul64 (v# 0) (v# 0))
  (.let_ "" (.sqrt64 (.sub64 (v# 2) (v# 0)))
  (.let_ "" (.mul64 (v# 0) (v# 0))
  (.tcons (v# 1) (.tcons
    (.div64 (.sub64 (.sub64 (.sub64 (v# 4) (v# 0)) (v# 2))
      (.add64 (fmsNIR true (v# 3) (v# 3) (v# 2)) (fmsNIR true (v# 1) (v# 1) (v# 0))))
      (.add64 (v# 1) (v# 1))) .tnil))))

theorem rootIR_eval (pool : Nat → Binary32) {Γ : List Ty} (A B : Binary64) (ρ : Env Γ) :
    rootIR.evalP pool (.cons B (.cons A ρ)) = ((rootDD A B).1, (rootDD A B).2, ()) := by
  simp only [rootIR, rootDD, Exp.evalP, Env.get, fmsNIR_eval]

/-- `quot`, on `[sl, s, x, …]`: `(X, c)`. -/
def quotIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [n, sl, s, x], [X, n, sl, s, x]
  .let_ "n" (.add64 (.f64 0x3ff0000000000000) (v# 1))
  (.let_ "X" (.div64 (v# 0) (v# 3))
  (.tcons (v# 0) (.tcons
    (.div64 (.add64 (.ite (.lt64 (v# 4) (.f64 0x26f0000000000000)) (.f64 0)
        (resNIR true (v# 0) (v# 4) (v# 1)))
      (.add64 (.sub64 (v# 3) (.sub64 (v# 1) (.f64 0x3ff0000000000000))) (v# 2))) (v# 1)) .tnil)))

theorem quotIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x s sl : Binary64) (ρ : Env Γ) :
    quotIR.evalP pool (.cons sl (.cons s (.cons x ρ))) = ((quot x s sl).1, (quot x s sl).2, ()) := by
  simp only [quotIR, quot, Exp.evalP, Env.get, resNIR_eval, decide_eq_true_eq]

/-- `asechK`, on `[x]`. -/
def asechKIR (W : L64Words) : Exp [.f64] .f64 :=
  .ite (.lt64 (v# 0) (.f64 0x0170000000000000))
    (.let_ "" (.f64 0x4043c133ab16db99)
      (.let_ "" (.div64 (.f64 0x3ff0000000000000) (.mul64 (v# 1) (.f64 0x4370000000000000)))
        (lnPNIR W)))
    -- [e, x], [A, e, x], [B, A, e, x], [sl, s, B, A, e, x], …
    (.let_ "e" (.sub64 (.f64 0x3ff0000000000000) (v# 0))
    (.let_ "" (.ite (.lt64 (v# 1) (.f64 0x3fe0000000000000)) (.f64 0x3ff0000000000000) (.add64 (v# 0) (v# 0)))
    (.let_ "" (.ite (.lt64 (v# 2) (.f64 0x3fe0000000000000)) (v# 2) (v# 1))
    (.unpack rootIR
    -- [x, sl, s, B, A, e, x], [s, x, …], [sl, s, x, …], [c, X, …], [X, c, X, …]
    (.let_ "x" (v# 5)
    (.let_ "" (v# 2)
    (.let_ "" (v# 2)
    (.unpack quotIR
    (.let_ "" (v# 0)
    (.let_ "" (v# 2) (lnPNIR W)))))))))))

theorem asechKIR_eval (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (asechKIR W).evalP pool (.cons x .nil) = asechK W x := by
  unfold asechKIR asechK split
  by_cases h : x < d64 0x3fe0000000000000 <;>
  simp only [h, Exp.evalP, Env.get, decide_eq_true_eq, lnPNIR_eval, rootIR_eval, quotIR_eval,
    Env.pushT, List.reverseAux, ite_true, ite_false]

/-- `asech`. -/
def asechIR (W : L64Words) : Exp [.f64] .f64 :=
  .ite (.lt64 (.f64 0) (v# 0))
    (.ite (.lt64 (v# 0) (.f64 0x3ff0000000000000)) (asechKIR W)
      (.ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.f64 0) (nan64 (v# 0))))
    (.ite (.eq (.bits64 (abs64 (v# 0))) (.word 0#64))
      (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64))) (nan64 (v# 0)))

/-- The program on the data `W`. -/
def asechFn (W : L64Words) (name : String) : Fn1D := ⟨name, asechIR W⟩

theorem asechFn_run (W : L64Words) (name : String) (x : Binary64) :
    (asechFn W name).run x = asechF W x := by
  unfold Fn1D.run asechFn Exp.eval asechIR abs64 asechF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, asechKIR_eval]
  rfl

end Mathri.Special.Asech.P0
