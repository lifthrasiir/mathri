/-
The reduction of the binary64 `asinh`: `t = a + √(1 + a²)` as a double-double `th + tl`, for
`2^-26 ≤ a ≤ 2^25`, with FMA.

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
def asinhR (a : Binary64) : Binary64 × Binary64 :=
  let a2h := a * a
  let a2l := ExecFloat.Binary.fma a a (-a2h)
  let s := sumOne a2h
  let r := ExecFloat.Binary.sqrt s.1
  (r, (ExecFloat.Binary.fma (-r) r s.1 + (s.2 + a2l)) / (r + r))

/-- `a + √(1 + a²)` as `(th, tl)`. -/
def asinhT (a : Binary64) : Binary64 × Binary64 :=
  let p := asinhR a
  let th := p.1 + a
  (th, (a - (th - p.1)) + p.2)

/-- `(tl, th)`, on `[a, …]` (`unpack` binds `th` on top). -/
def asinhTIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [a2h, a, …]
  .let_ (.mul64 (v# 0) (v# 0))
  -- [a2l, a2h, a, …]
  (.let_ (.fma64 (v# 1) (v# 1) (.neg64 (v# 0)))
  -- [bg, a2l, a2h, a, …]
  (.let_ (.ite (.lt64 (v# 1) (.f64 wOne64)) (.f64 wOne64) (v# 1))
  -- [sm, bg, a2l, a2h, a, …]
  (.let_ (.ite (.lt64 (v# 2) (.f64 wOne64)) (v# 2) (.f64 wOne64))
  -- [sh, sm, bg, a2l, a2h, a, …]
  (.let_ (.add64 (v# 1) (v# 0))
  -- [sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ (.sqrt64 (v# 1))
  -- [rl, r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ (.div64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 0) (v# 2)) (.add64 (v# 1) (v# 5)))
      (.add64 (v# 0) (v# 0)))
  -- [th, rl, r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ (.add64 (v# 1) (v# 8))
  (.tcons (.add64 (.sub64 (v# 9) (.sub64 (v# 0) (v# 2))) (v# 1)) (.tcons (v# 0) .tnil))))))))))

theorem asinhTIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    asinhTIR.evalP pool (.cons a ρ) = ((asinhT a).2, (asinhT a).1, ()) := by
  simp only [asinhTIR, asinhT, asinhR, sumOne, Exp.evalP, Env.get, decide_eq_true_eq]

end Mathri.Asinh
