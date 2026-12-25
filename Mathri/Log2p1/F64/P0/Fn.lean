/-
The binary64 `log2p1_p0` programs as MathriIR programs, and their Lean model (`lp0F`), with FMA
(`nf = false`) or without (`nf = true`). On the word `ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-56                          x·K                     K = RN(1/log 2); ±0 give ±0
    ax < 2^-40                          p + (e + x·(Kl + x·K2)) p = RN(x·K), e = x·K - p exactly
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                            h + (l + c·K)           c = RN(T/X), 0 from 2^1022
      +∞                                x
      +NaN                              NaN
    x = -1                              -∞                      divide-by-zero
    otherwise (x < -1, -∞, -NaN)        NaN                     invalid

`K + Kl` is a double-double of `1/log 2` and `K2 = -K/2`. The main path takes `X + T = 1 + x`
exactly (`Mathri.Log1p.log1pT`), and `(h, l)` from the kernel of the binary64 `log2_p0` on `X`
(`Mathri.Log2.l64pKer`, without FMA `l64nKer`): `log2(1 + x) = log2 X + log2(1 + T/X)`, and the
second term is `c·K` up to `2^-102`. From `2^1022` on, `c = 0`: `T/X` would underflow.
-/
module

public import Mathri.Log2.F64.P0.Fn
public import Mathri.Log2.F64.P0.NoFma.Fn
public import Mathri.Log1p.F64.OnePlus
public import Mathri.F64.FmaN
public import Mathri.F64.Word
public import Mathri.Log2p1.F64.Shell

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 8000

/-- `K = RN(1/log 2) = 0x1.71547652b82fep+0`. -/
def wKh : Nat := 0x3ff71547652b82fe
/-- `Kl = 0x1.777d0ffda0d24p-56`, `K + Kl ≈ 1/log 2`. -/
def wKl : Nat := 0x3c7777d0ffda0d24
/-- `K2 = -K/2`. -/
def wK2 : Nat := 0xbfe71547652b82fe

/-! ## The Lean model -/

/-- `log2`'s faithful kernel: with FMA, or without. -/
def lp0Body (nf : Bool) (W : L64Words) :
    Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64 :=
  if nf then l64nBody W else l64pBody W

/-- The small arm, `2^-56 ≤ |x| < 2^-40`. -/
def lp0Small (nf : Bool) (x : Binary64) : Binary64 :=
  x * d64 wKh + (fmsN nf x (d64 wKh) (x * d64 wKh) + x * (d64 wKl + x * d64 wK2))

/-- The main arm. -/
noncomputable def lp0Main (nf : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  let X := (Mathri.Log1p.log1pT x).1
  let T := if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2 else d64 wZero64
  let c := T / X
  let r := l64KerB (lp0Body nf W) W X (d64 w1024)
  r.1 + (r.2 + c * d64 wKh)

/-- Below `2^-40`. -/
def lp0Tiny (nf : Bool) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3c70000000000000 then x * d64 wKh else lp0Small nf x

/-- `log2p1`. -/
noncomputable def lp0F (nf : Bool) (W : L64Words) : Binary64 → Binary64 :=
  lpShell64 0x3d70000000000000 (lp0Tiny nf) (lp0Main nf W)

/-! ## The program -/

/-- The kernel on `[X, a, …]`. -/
def lp0KerIR (nf : Bool) (W : L64Words) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  match nf with
  | false => l64pKerIR W
  | true => l64nKerIR W

theorem lp0KerIR_eval (nf : Bool) (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (lp0KerIR nf W).evalP pool (.cons x (.cons a ρ)) =
      ((l64KerB (lp0Body nf W) W x a).1, (l64KerB (lp0Body nf W) W x a).2, ()) := by
  cases nf
  · exact l64pKerIR_eval W pool x a ρ
  · exact l64nKerIR_eval W pool x a ρ

/-- The main arm, on `[ax, ux, x]`. -/
def lp0MainIR (nf : Bool) (W : L64Words) : Exp [.u64, .u64, .f64] .f64 :=
  -- [x, ax, ux, x], then [ax, x, ax, ux, x]
  .let_ "x" (v# 2) (.let_ "ax" (v# 1)
  -- [T, X, ax, x, ax, ux, x]
  (.note (.rem "1 + x = X + T exactly (X rounded, T the error).") <|
   .unpack (names := ["X", "T"]) Mathri.Log1p.log1pTIR
  -- [c, T, X, …], [a, c, T, X, …], [X, a, c, T, X, …]
  (.note (.rem "c = T/X (0 from |x| >= 2^1022, where T/X would underflow).") <|
   .let_ "c" (.div64 (.ite (.ult (v# 2) (.word 0x7fd0000000000000#64)) (v# 0) (.f64 wZero64)) (v# 1))
  (.let_ "a" (.f64 w1024) (.let_ "X" (v# 3)
  -- [l, h, X, a, c, …]
  (.note (.rem "\n(h, l) ~ log2(X) from the faithful log2 kernel.") <|
   .unpack (names := ["h", "l"]) (lp0KerIR nf W)
    (.note (.rem "log2(1 + x) = log2(X) + log2(1 + c) ~ h + (l + c/log 2).") <|
     .add64 (v# 1) (.add64 (v# 0) (.mul64 (v# 4) (.f64 wKh))))))))))

/-- The small arms, on `[ax, ux, x]`: a branch, as the products of the second arm underflow for
the smallest `x`. -/
def lp0SmallIR (nf : Bool) : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "|x| < 2^-56: x/log 2 rounded is enough.") <|
  .ite (.ult (v# 0) (.word 0x3c70000000000000#64)) (.mul64 (v# 2) (.f64 wKh))
  -- [p, ax, ux, x]
  (.note (.rem "|x| < 2^-40: add the error of the product, Kl and the x^2 term.") <|
   .let_ "p" (.mul64 (v# 2) (.f64 wKh))
  -- [e, p, ax, ux, x]
  (.let_ "e" (fmsNIR nf (v# 3) (.f64 wKh) (v# 0))
  -- [t, e, p, ax, ux, x]
  (.let_ "t" (.mul64 (v# 4) (.add64 (.f64 wKl) (.mul64 (v# 4) (.f64 wK2))))
  (.add64 (v# 2) (.add64 (v# 1) (v# 0))))))

/-- `log2p1`. -/
def lp0IR (nf : Bool) (W : L64Words) : Exp [.f64] .f64 :=
  lpShell64IR 0x3d70000000000000#64 (lp0SmallIR nf) (lp0MainIR nf W)

/-! ## The program computes the model -/

private theorem lp0MainIR_eval (nf : Bool) (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lp0MainIR nf W).evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      lp0Main nf W x := by
  simp only [lp0MainIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    Mathri.Log1p.log1pTIR_eval, lp0KerIR_eval, decide_eq_true_eq]
  rfl

private theorem lp0SmallIR_eval (nf : Bool) (pool : Nat → Binary32) (x : Binary64) :
    (lp0SmallIR nf).evalP pool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      lp0Tiny nf x := by
  simp only [lp0SmallIR, Exp.evalP, Env.get, fmsNIR_eval, decide_eq_true_eq]
  rfl

private theorem lp0IR_eval (nf : Bool) (W : L64Words) (x : Binary64) :
    (lp0IR nf W).eval (.cons x .nil) = lp0F nf W x :=
  lpShell64IR_eval _ _ _ _ _ (fun pool x => lp0SmallIR_eval nf pool x)
    (fun pool x => lp0MainIR_eval nf W pool x) x

/-- The function an instance names. -/
def lp0Fn (nf : Bool) (W : L64Words) (name : String) : Fn1D := ⟨name, lp0IR nf W⟩

theorem lp0Fn_run (nf : Bool) (W : L64Words) (name : String) (x : Binary64) :
    (lp0Fn nf W name).run x = lp0F nf W x := lp0IR_eval nf W x

end Mathri.Log2p1
