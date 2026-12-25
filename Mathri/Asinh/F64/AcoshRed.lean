/-
The reduction of the binary64 `acosh`: `t = x + √(x² - 1)` as a double-double `th + tl`, for
`1 < x < 2^25`, with FMA, or without (`nf`: `Mathri.F64.fmsN`, `resN` give the same values). With `u = x - 1`, `x² - 1 = u² + 2u`:

    u   = x - 1                                   exact
    a2h = u·u,  a2l = fma(u, u, -a2h)             a2h + a2l = u² exactly
    v   = u + u                                   exact
    (bg, sm) = a2h < v ? (v, a2h) : (a2h, v)
    sh = bg + sm,  sl = sm - (sh - bg)            Fast2Sum: sh + sl = a2h + 2u exactly
    r  = √sh
    rl = (fma(-r, r, sh) + (sl + a2l))/(r + r)    the Newton correction: r + rl ≈ √(x² - 1)
    th = x + r,  tl = (r - (th - x)) + rl         Fast2Sum: x ≥ r

`th + tl` is within `t/2^98` of `t`, with `th ≥ 1` and `|tl| ≤ th/2^48`
(`Mathri.Asinh.acoshT_spec`).
-/
module

public import Mathri.Log2.F64.Fn
public import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- `p + q` as `sh + sl` for `p, q ≥ 0`, by Fast2Sum with the larger term first. -/
def sumTwo (p q : Binary64) : Binary64 × Binary64 :=
  let bg := if p < q then q else p
  let sm := if p < q then p else q
  let sh := bg + sm
  (sh, sm - (sh - bg))

/-- `√(x² - 1)` as `(r, rl)`. -/
def acoshR (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let u := x - d64 wOne64
  let a2h := u * u
  let a2l := fmsN nf u u a2h
  let s := sumTwo a2h (u + u)
  let r := ExecFloat.Binary.sqrt s.1
  (r, (resN nf r r s.1 + (s.2 + a2l)) / (r + r))

/-- `x + √(x² - 1)` as `(th, tl)`. -/
def acoshT (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let p := acoshR nf x
  let th := x + p.1
  (th, (p.1 - (th - x)) + p.2)

/-- `(tl, th)`, on `[x, …]` (`unpack` binds `th` on top). -/
def acoshTIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [u, x, …]
  .note (.rem "\nth + tl ~ x + sqrt(x^2 - 1). With u = x - 1 (exact), x^2 - 1 = u^2 + 2u.") <|
  .let_ "u" (.sub64 (v# 0) (.f64 wOne64))
  -- [a2h, u, x, …]
  (.let_ "a2h" (.mul64 (v# 0) (v# 0))
  -- [a2l, a2h, u, x, …]
  (.let_ "a2l" (fmsNIR nf (v# 1) (v# 1) (v# 0))
  -- [v, a2l, a2h, u, x, …]
  (.note (.rem "Fast2Sum of u^2 and 2u, larger term first: sh + sl = a2h + 2u") <|
  .let_ "v" (.add64 (v# 2) (v# 2))
  -- [bg, v, a2l, a2h, u, x, …]
  (.let_ "bg" (.ite (.lt64 (v# 2) (v# 0)) (v# 0) (v# 2))
  -- [sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "sm" (.ite (.lt64 (v# 3) (v# 1)) (v# 3) (v# 1))
  -- [sh, sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "sh" (.add64 (v# 1) (v# 0))
  -- [sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "sl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [r, sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.note (.rem "r + rl ~ sqrt(x^2 - 1): square root and Newton correction") <|
  .let_ "r" (.sqrt64 (v# 1))
  -- [rl, r, sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "rl" (.div64 (.add64 (resNIR nf (v# 0) (v# 0) (v# 2)) (.add64 (v# 1) (v# 6)))
      (.add64 (v# 0) (v# 0)))
  -- [th, rl, r, sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.note (.rem "Fast2Sum of x + r (x >= r), plus rl in the low part") <|
  .let_ "th" (.add64 (v# 10) (v# 1))
  (.tcons (.add64 (.sub64 (v# 2) (.sub64 (v# 0) (v# 11))) (v# 1)) (.tcons (v# 0) .tnil))))))))))))

theorem acoshTIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) :
    (acoshTIR nf).evalP pool (.cons x ρ) = ((acoshT nf x).2, (acoshT nf x).1, ()) := by
  simp only [acoshTIR, acoshT, acoshR, sumTwo, Exp.evalP, Env.get, decide_eq_true_eq,
    fmsNIR_eval, resNIR_eval]

end Mathri.Asinh
