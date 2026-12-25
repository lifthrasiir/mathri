/-
The reduction of the binary64 `asinh`: `t = a + √(1 + a²)` as a double-double `th + tl`, for
`2^-26 ≤ a ≤ 2^25`, with FMA, or without (`nf`: `Mathri.F64.fmsN`, `resN` give the same values).

    a2h = a·a,  a2l = fma(a, a, -a2h)            a2h + a2l = a² exactly
    (bg, sm) = a2h < 1 ? (1, a2h) : (a2h, 1)
    sh = bg + sm,  sl = sm - (sh - bg)            Fast2Sum: sh + sl = 1 + a2h exactly
    r  = √sh
    rl = (fma(-r, r, sh) + (sl + a2l))/(r + r)    the Newton correction: r + rl ≈ √(1 + a²)
    th = r + a,  tl = (a - (th - r)) + rl         Fast2Sum: r ≥ a

`th + tl` is within `t/2^98` of `t`, with `th ≥ 1` and `|tl| ≤ th/2^48`
(`Mathri.Asinh.asinhT_spec`).
-/
module

public import Mathri.Log2.F64.Fn
public import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- `1 + p` as `sh + sl`, by Fast2Sum with the larger term first. -/
def sumOne (p : Binary64) : Binary64 × Binary64 :=
  let bg := if p < d64 wOne64 then d64 wOne64 else p
  let sm := if p < d64 wOne64 then p else d64 wOne64
  let sh := bg + sm
  (sh, sm - (sh - bg))

/-- `√(1 + a²)` as `(r, rl)`. -/
def asinhR (nf : Bool) (a : Binary64) : Binary64 × Binary64 :=
  let a2h := a * a
  let a2l := fmsN nf a a a2h
  let s := sumOne a2h
  let r := ExecFloat.Binary.sqrt s.1
  (r, (resN nf r r s.1 + (s.2 + a2l)) / (r + r))

/-- `a + √(1 + a²)` as `(th, tl)`. -/
def asinhT (nf : Bool) (a : Binary64) : Binary64 × Binary64 :=
  let p := asinhR nf a
  let th := p.1 + a
  (th, (a - (th - p.1)) + p.2)

/-- `(tl, th)`, on `[a, …]` (`unpack` binds `th` on top). -/
def asinhTIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [a2h, a, …]
  .note (.rem "t = a + sqrt(1 + a^2) as a double-double th + tl, for 2^-26 <= a <= 2^25.
      a^2 = a2h + a2l exactly.") <|
  .let_ "a2h" (.mul64 (v# 0) (v# 0))
  -- [a2l, a2h, a, …]
  (.let_ "a2l" (fmsNIR nf (v# 1) (v# 1) (v# 0))
  -- [bg, a2l, a2h, a, …]
  (.note (.rem "sh + sl = 1 + a2h exactly: Fast2Sum, with the larger of 1 and a2h first.") <|
   .let_ "bg" (.ite (.lt64 (v# 1) (.f64 wOne64)) (.f64 wOne64) (v# 1))
  -- [sm, bg, a2l, a2h, a, …]
  (.let_ "sm" (.ite (.lt64 (v# 2) (.f64 wOne64)) (v# 2) (.f64 wOne64))
  -- [sh, sm, bg, a2l, a2h, a, …]
  (.let_ "sh" (.add64 (v# 1) (v# 0))
  -- [sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ "sl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.note (.rem "sqrt(1 + a^2) = r + rl: the square root of sh, and one Newton correction from
      the exact residual sh - r^2 and the low parts.") <|
   .let_ "r" (.sqrt64 (v# 1))
  -- [rl, r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ "rl" (.div64 (.add64 (resNIR nf (v# 0) (v# 0) (v# 2)) (.add64 (v# 1) (v# 5)))
      (.add64 (v# 0) (v# 0)))
  -- [th, rl, r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.note (.rem "t = th + tl by Fast2Sum, since r >= a.") <|
   .let_ "th" (.add64 (v# 1) (v# 8))
  (.tcons (.add64 (.sub64 (v# 9) (.sub64 (v# 0) (v# 2))) (v# 1)) (.tcons (v# 0) .tnil))))))))))

theorem asinhTIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (asinhTIR nf).evalP pool (.cons a ρ) = ((asinhT nf a).2, (asinhT nf a).1, ()) := by
  simp only [asinhTIR, asinhT, asinhR, sumOne, Exp.evalP, Env.get, decide_eq_true_eq,
    fmsNIR_eval, resNIR_eval]

end Mathri.Asinh
