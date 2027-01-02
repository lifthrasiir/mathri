/-
The kernel of the correctly rounded binary64 `sincos` without FMA, in any rounding mode: the polynomials of
`Mathri.Sin.anKer` once, its sums at the rows `i` and `i + 64`.
-/
module

public import Mathri.Sin.F64.AnyMode.NoFma.Fn

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats

set_option maxRecDepth 20000

/-- `anSide` at the row `i mod 256`, on `[c, v, rh, i]`. -/
def nfSideIR (ws : List (BitVec 64)) : Exp [.f64, .f64, .f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "h + l ~ sin(i*pi/128 + rh + rl), in any mode. The table row i mod 256 holds sin and cos of i*pi/128 as \
      sh + sl and ch + cl.") <|
    .let_ "j" (.shl (v# 3) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  -- [cl, ch, sl, sh, j, c, v, rh, i]
  (.note (.rem "\nh = sh + ch*rh, he its rounding error (rounded once more), pe that of ch*rh (exact).") <|
    .let_ "p" (.mul64 (v# 1) (v# 7))
  (.let_ "pe" (peIR false (v# 2) (v# 8) (v# 0))
  (.let_ "h" (.add64 (v# 5) (v# 1))
  (.let_ "he" (.add64 (.sub64 (v# 6) (v# 0)) (v# 2))
    (.note (.rem "l collects all below h: he, sl, cl*rh, sh*(cos r - 1) and ch*(sin r - r + rl).") <|
     .tcons (v# 1) (.tcons (maIR false (v# 5) (v# 10) (maIR false (v# 7) (v# 9) (.add64 (.add64 (v# 0) (v# 6))
      (maIR false (v# 4) (v# 11) (v# 2))))) .tnil))))))))))

/-- Both sums, on `[rl, rh, i]`. -/
def nfSinCosKerIR (ws : List (BitVec 64)) : Exp [.f64, .f64, .u32] (.tup [.f64, .f64, .f64, .f64]) :=
  .note (.rem "Polynomials: v ~ sin r - r + rl and c ~ cos r - 1.") <|
  .let_ "r" (.add64 (v# 1) (v# 0))
  (.let_ "z" (.mul64 (v# 0) (v# 0))
  (.let_ "r3" (.mul64 (v# 1) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (maIR false (v# 1) (maIR false (v# 2) (maIR false (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 4))
  (.let_ "c" (.mul64 (v# 3) (maIR false (v# 1) (.f64 wqC6) (maIR false (v# 3) (.f64 wqC4) (.f64 wNH))))
  -- [c, v, z4, r3, z, r, rl, rh, i]
  (.unpack (ts := [.f64, .f64]) (names := ["hs", "ls"])
    (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "rh", "v", "c"]) "trig64_any_nf_side" .hot (nfSideIR ws)
      (.tcons (v# 8) (.tcons (v# 7) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
  (.note (.rem "cos x = sin(x + pi/2): the row 64 further on.") <|
   .unpack (ts := [.f64, .f64]) (names := ["hc", "lc"])
    (.call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "rh", "v", "c"]) "trig64_any_nf_side" .hot (nfSideIR ws)
      (.tcons (.iadd (v# 10) (.word 64#32)) (.tcons (v# 9) (.tcons (v# 3) (.tcons (v# 2) .tnil)))))
    (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))))

theorem nfSinCosKerIR_evalM (ws : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (i : BitVec 32)
    (rh rl : Binary64) :
    (nfSinCosKerIR ws).evalM m pool (.cons rl (.cons rh (.cons i .nil))) =
      ((anKer ws m false i rh rl).1, (anKer ws m false i rh rl).2,
        (anKer ws m false (i + 64#32) rh rl).1, (anKer ws m false (i + 64#32) rh rl).2, ()) := by
  simp only [nfSinCosKerIR, nfSideIR, Exp.evalM, maIR_evalM, peIR_evalM, Env.get, Env.pushT, List.reverseAux, anKer,
    anSide, anPoly]

end Mathri.Special.Sincos
