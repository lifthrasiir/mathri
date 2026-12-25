/-
The FMA-free binary64 `log2_p0` as a MathriIR program: `l64pFn` (`Mathri.Log2.F64.P0.Fn`) with the
body `l64nBody` (`Mathri.Log2.F64.P0.NoFma.Kernel`), around the same reduction, tables and shell.

    the reduction of p0 on x': kk, j, z, R = R[j], s0 = (kk - a) + Lh[j]
    zh = hi(z, 29),  zo = z - zh,  rh = hi(R, 31)
    A = zh·R - 1,  B = zo·R,  E = zo·(R - rh) - (B - zo·rh)
    wh = A + B,  zl = ((A - wh) + B) + E                      wh + RN⁻¹(zl) = z·R - 1
    th = hi(wh, 27)·c1,  t1 = (wh - hi(wh, 27))·c1
    q  = w2·(w2·(wh·C7 + C6) + (wh·C5 + C4)) + (wh·C3 + C2),  w2 = wh·wh
    lo = (wh·cl + zl·C1h) + (wh·(wh + (zl + zl)))·q
    h  = s0 + th,  e = (s0 - h) + th,  l = ((e + t1) + lo) + Ll[j]

The words `c1 = hi(C1h, 30)` and `cl = RN((C1h - c1) + C1l)` are computed from `p0`'s.
-/
module

import Mathri.Log2.F64.P0.Fn
public import Mathri.Log2.F64.P0.NoFma.Kernel
public import Mathri.Log2.F64.P1.NoFma.Fn

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats

/-! ## The Lean model -/

/-- The kernel: `(h, l)`. -/
abbrev l64nKer (W : L64Words) : Binary64 → Binary64 → Binary64 × Binary64 :=
  l64KerB (l64nBody W) W

/-- The main path. -/
def l64nMainF (W : L64Words) (x : Binary64) : Binary64 :=
  let p := l64Pre x
  let r := l64nKer W p.1 p.2.1
  r.1 + r.2

/-! ## The program -/

/-- The kernel on `x` on top of `a`: the tuple `(h, l)`. -/
def l64nKerIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [x, a]
  (.note (.rem "Reduction: x' = 2^(kk - a) * z with z in about [0.7, 1.4).") <|
   .note (.rem "The bits j of u above bit 45 select R = R[j], near 1/z, from the tables.") <|
   .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x, a]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x, a]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x, a]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x, a]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x, a]
  (.let_ "r" (l64TabIR W.R (v# 1))
  -- s0: [r, z, iw, kk, u, ix, x, a]
  (.note (.rem "s0 + ll = (kk - a) - log2(R), from the two-part table.") <|
   .let_ "s0" (.add64 (.sub64 (.cvt64 (v# 3)) (v# 7)) (l64TabIR W.Lh (v# 2)))
  -- ll: [s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "ll" (l64TabIR W.Ll (v# 3))
  -- zh: [ll, s0, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nWithout FMA: w = z*R - 1 = wh + zl. Splitting z = zh + zo and R at rh") <|
   .note (.rem "makes A = zh*R - 1 and E = zo*R - B exact, with B = zo*R rounded.") <|
   .let_ "zh" (hiIR (v# 3) 29)
  -- zo: [zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "zo" (.sub64 (v# 4) (v# 0))
  -- rh: [zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "rh" (hiIR (v# 4) 31)
  -- A: [rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "A" (.sub64 (.mul64 (v# 2) (v# 5)) (.f64 wOne64))
  -- B: [A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "B" (.mul64 (v# 2) (v# 6))
  -- E: [B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "E" (.sub64 (.mul64 (v# 3) (.sub64 (v# 7) (v# 2))) (.sub64 (v# 0) (.mul64 (v# 3) (v# 2))))
  -- wh: [E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "wh" (.add64 (v# 2) (v# 1))
  -- zl: [wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "zl" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  -- w1: [zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nth + t1 = wh * c1 exactly, c1 the high 23 bits of C1h; wh is split too.") <|
   .let_ "w1" (hiIR (v# 1) 27)
  -- th: [w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "th" (.mul64 (v# 0) (.f64 (wC1a W)))
  -- t1: [th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "t1" (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 (wC1a W)))
  -- w2: [t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "q: the higher terms of the polynomial for log2(1 + w), by Estrin's scheme.") <|
   .let_ "w2" (.mul64 (v# 4) (v# 4))
  -- q: [w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "q" (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 5) (.f64 W.wC7)) (.f64 W.wC6))) (.add64 (.mul64 (v# 5) (.f64 W.wC5)) (.f64 W.wC4)))) (.add64 (.mul64 (v# 5) (.f64 W.wC3)) (.f64 W.wC2h)))
  -- lo: [q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "lo: the small terms, with cl = (C1h - c1) + C1l the rest of the coefficient.") <|
   .let_ "lo" (.add64 (.add64 (.mul64 (v# 6) (.f64 (wC1b W))) (.mul64 (v# 5) (.f64 W.wC1h))) (.mul64 (.mul64 (v# 6) (.add64 (v# 6) (.add64 (v# 5) (v# 5)))) (v# 0)))
  -- h: [lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nh + e = s0 + th exactly; the result is h + l.") <|
   .let_ "h" (.add64 (v# 15) (v# 4))
  -- e: [h, lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "e" (.add64 (.sub64 (v# 16) (v# 0)) (v# 5))
  -- [e, h, lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.tcons (v# 1) (.tcons (.add64 (.add64 (.add64 (v# 0) (v# 5)) (v# 2)) (v# 16)) .tnil))))))))))))))))))))))))))

set_option maxRecDepth 4000 in
theorem l64nKerIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x a : Binary64)
    (ρ : Env Γ) :
    (l64nKerIR W).evalP pool (.cons x (.cons a ρ)) = ((l64nKer W x a).1, (l64nKer W x a).2, ()) := by
  simp only [l64nKerIR, hiIR, l64TabIR, Exp.evalP, Env.get]
  rfl

/-- The main path. -/
def l64nMainIR (W : L64Words) : Exp [.u64, .f64] .f64 :=
  .note (.rem "A subnormal x is scaled by 2^52; its exponent offset a is 1076, not 1024.") <|
  .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (v# 2)
      (.f64 w2p52)) (v# 2))
  -- [x', a, ux, x]
  (.unpack (names := ["h", "l"]) (l64nKerIR W)
  -- [l, h, x', a, ux, x]
  (.note (.rem "Faithfully rounded log2(x).") <|
   .add64 (v# 1) (v# 0))))

private theorem l64nMainIR_eval (W : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (l64nMainIR W).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      l64nMainF W x := by
  simp only [l64nMainIR, l64nMainF, l64Pre, Exp.evalP, l64nKerIR_eval, Env.pushT, List.reverseAux,
    Env.get, decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte]

/-- The function an instance names. -/
def l64nFn (W : L64Words) (name : String) : Fn1D := ⟨name, l64ShellIR (l64nMainIR W)⟩

theorem l64nFn_run (W : L64Words) (name : String) (x : Binary64) :
    (l64nFn W name).run x = l64Shell (l64nMainF W) x :=
  l64ShellIR_eval (fun x => l64nMainIR_eval W _ x) x

end Mathri.Log2
