/-
The reduction of the binary64 `atanh`: `t = (1 + a)/(1 - a)` as a double-double `q + ql`, for
`2^-26 ≤ a < 1`, with FMA, or without (`nf`): `r` by `Mathri.F64.resN`, the same value, and
`ql`'s numerator in two roundings (`fnmaN`).

    nh = 1 + a,  nl = a - (nh - 1)                Fast2Sum: nh + nl = 1 + a exactly
    dh = 1 - a,  dl = (1 - dh) - a                1 - dh is exact: dl ≈ (1 - a) - dh
    q  = nh/dh
    r  = fma(-q, dh, nh)                          nh - q·dh
    ql = fma(-q, dl, r + nl)/dh                   ≈ ((1 + a) - q·(1 - a))/(1 - a)

`q + ql` is within `t/2^98` of `t`, with `q ≥ 1` and `|ql| ≤ q/2^48`
(`Mathri.Asinh.atanhT_spec`).
-/
module

public import Mathri.Log2.F64.Fn
public import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- `(1 + a)/(1 - a)` as `(q, ql)`. -/
def atanhT (nf : Bool) (a : Binary64) : Binary64 × Binary64 :=
  let nh := d64 wOne64 + a
  let nl := a - (nh - d64 wOne64)
  let dh := d64 wOne64 - a
  let dl := (d64 wOne64 - dh) - a
  let q := nh / dh
  let r := resN nf q dh nh
  (q, fnmaN nf q dl (r + nl) / dh)

/-- `(ql, q)`, on `[a, …]` (`unpack` binds `q` on top). -/
def atanhTIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [nh, a, …]
  .note (.rem "q + ql ~= (1 + a)/(1 - a) as a double-double, for 2^-26 <= a < 1.\nFirst 1 + a = nh \
      + nl exactly (Fast2Sum).") <|
  .let_ "nh" (.add64 (.f64 wOne64) (v# 0))
  -- [nl, nh, a, …]
  (.let_ "nl" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64)))
  -- [dh, nl, nh, a, …]
  (.note (.rem "1 - a = dh + dl, q = nh/dh, and ql is the division's remainder over dh:\n((1 + a) \
      - q*(1 - a))/(1 - a)") <|
  .let_ "dh" (.sub64 (.f64 wOne64) (v# 2))
  -- [dl, dh, nl, nh, a, …]
  (.let_ "dl" (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 3))
  -- [q, dl, dh, nl, nh, a, …]
  (.let_ "q" (.div64 (v# 3) (v# 1))
  (.tcons (.div64 (fnmaNIR nf (v# 0) (v# 1)
      (.add64 (resNIR nf (v# 0) (v# 2) (v# 4)) (v# 3))) (v# 2))
    (.tcons (v# 0) .tnil))))))

theorem atanhTIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (atanhTIR nf).evalP pool (.cons a ρ) = ((atanhT nf a).2, (atanhT nf a).1, ()) := by
  simp only [atanhTIR, atanhT, Exp.evalP, Env.get, fnmaNIR_eval, resNIR_eval]

end Mathri.Asinh
