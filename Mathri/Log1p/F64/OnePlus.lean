/-
`1 + x` as an exact double-double `X + T` (`Mathri.Log1p.log1pT`, `log1pT_spec` in
`Mathri.Log1p.F64.P0.Red`), as a MathriIR expression in any context `[ax, x, …]` (`log1pTIR`,
`ax` the word of `|x|`): Fast2Sum of `1` and `x`, the larger first, below `2^53`, and `(x, 1)` from
`2^53` up. For the binary64 functions of `log(1 + x)` (`log1p`, and `log2p1`, `log10p1`).
-/
module

public import Mathri.Log1p.F64.P0.Fn

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `(X, T)` with `X + T = 1 + x`, on `[ax, x, …]`. -/
def log1pTIR {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [bg, ax, x, …]
  .note (.rem "1 + x = X + T exactly: Fast2Sum of the larger (bg) and the smaller")
    <| .note (.rem "(sm) of 1 and |x| by magnitude; from 2^53 up, (X, T) = (x, 1).")
  <| .let_ "bg" (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.f64 wOne64) (v# 1))
  -- [sm, bg, ax, x, …]
  (.let_ "sm" (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (v# 2) (.f64 wOne64))
  -- [th, sm, bg, ax, x, …]
  (.let_ "th" (.add64 (v# 1) (v# 0))
  -- [tl, th, sm, bg, ax, x, …]
  (.let_ "tl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  (.tcons (.ite (.ult (v# 4) (.word 0x4340000000000000#64)) (v# 1) (v# 5))
    (.tcons (.ite (.ult (v# 4) (.word 0x4340000000000000#64)) (v# 0) (.f64 wOne64)) .tnil)))))

theorem log1pTIR_eval {Γ : List Ty} (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (log1pTIR (Γ := Γ)).evalP pool (.cons (absW x) (.cons x ρ)) =
      ((log1pT x).1, (log1pT x).2, ()) := by
  simp only [log1pTIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Log1p
