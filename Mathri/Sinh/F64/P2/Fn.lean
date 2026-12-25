/-
The binary64 `cosh_p2`, `sinh_p2` and `tanh_p2` as MathriIR programs, and their Lean models.

They run `exp_p1`'s reduction and table (`Mathri.Exp.efP1Z`, `Mathri.Exp2.p1TF`) in place of the
double-double kernel of `p0`. The kernel on `a = |x|`, `0 ≤ a < 26` (`h2KerF`):

    s  = fma(a, INV, SH);  n = s - SH                    n = round(256·a/log 2), SH = 1.5·2^52
    z  = fma(-n, L2L, fma(-n, L2H, a))                  ≈ a - n·log 2/256, |z| ≤ 0.00136
    sb = bits(s)                                        ends in n
    tp = ofBits(T[wp mod 256] + ((wp >>> 8) <<< 52)),  wp = sb - 256      = 2^(k-1)·T[j]
    tm = ofBits(T[wm mod 256] + ((wm >>> 8) <<< 52)),  wm = KM - sb       the same for -n
    w  = z·z;  e2 = w·fma(w, C4, C2);  o = fma(z·w, fma(w, C5, C3), z)
    pp = e2 + o ≈ e^z - 1,  pm = e2 - o ≈ e^-z - 1

with `n = 256·k + j`, `KM = 2·bits(SH) - 256`, so `tp·(1 + pp) ≈ e^a/2` and `tm·(1 + pm) ≈ e^-a/2`.
The paths:

    cosh, a < 26:          S = tp + tm,  Sl = tm - (S - tp)              Fast2Sum, tp ≥ tm
                           y = S + fma(tp, pp, fma(tm, pm, Sl))
    sinh, 1/2 ≤ a < 26:    D = tp - tm,  Dl = (tp - D) - tm              exact, tp ≥ tm
                           y = D + fma(tp, pp, fma(-tm, pm, Dl))
    sinh, 2^-27 ≤ a < 1/2: w = a·a,  y = fma(a·w, S3 + w·(S5 + … + w·S13), a)     Horner, FMA
    tanh, 2^-27 ≤ a < 9/16: w = a·a,  p = P0 + w·(P1 + w·(P2 + w·P3)),  d = 1 + w·(D1 + … + w·D4)
                           y = fma(a·w, p/d, a)                          a·(1 + w·p/d), Padé
    tanh, 9/16 ≤ a < 19:   `exp_p1`'s fast path on 2a, with t + 1 in place of t:
                           d = fma(t, z·q, t + 1) ≈ 1 + e^(2a),  y = 1 - 2/d

Elsewhere (`±0`, tiny, large, `±∞`, NaN) each runs the program `f0` it is given, `p0` in practice,
as a cold call. `sinh` and `tanh` put the sign of `x` back by negating. The programs need FMA.
-/
module

public import Mathri.Exp.F64.P1.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- The words of the programs: `exp_p1`'s (reduction, table, `C2 … C4`), `C5 ≈ 1/120`, the
coefficients of `sinh`'s polynomial and those of `tanh`'s Padé approximant. -/
structure H2Words where
  V : Ef64P1Words
  wC5 : Nat
  wS3 : Nat
  wS5 : Nat
  wS7 : Nat
  wS9 : Nat
  wS11 : Nat
  wS13 : Nat
  wP0 : Nat
  wP1 : Nat
  wP2 : Nat
  wP3 : Nat
  wD1 : Nat
  wD2 : Nat
  wD3 : Nat
  wD4 : Nat

/-- `2·bits(SH) - 256`: `KM - sb` is the word for `-n`, less 256. -/
def wKM : BitVec 64 := 0x866fffffffffff00#64
/-- `2`. -/
def wTwo64 : Nat := 0x4000000000000000
/-- `2^-27`, `1/2`, `9/16`, `19`, `26`: the bounds of the paths. -/
def wLo27 : BitVec 64 := 0x3e40000000000000#64
def wHalfB : BitVec 64 := 0x3fe0000000000000#64
def w916B : BitVec 64 := 0x3fe2000000000000#64
def w19B : BitVec 64 := 0x4033000000000000#64
def w26B : BitVec 64 := 0x403a000000000000#64

/-! ## The Lean model -/

/-- The kernel on `a`: `(tp, tm, pp, pm)`. -/
def h2KerF (W : H2Words) (a : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let s := ExecFloat.Binary.fma a (d64 W.V.wInv) (d64 wSH52)
  let z := efP1Z W.V a s
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let tp := p1TF W.V.T (sb - 256#64)
  let tm := p1TF W.V.T (wKM - sb)
  let w := z * z
  let e2 := w * ExecFloat.Binary.fma w (d64 W.V.E.wC4) (d64 W.V.E.wC2)
  let o := ExecFloat.Binary.fma (z * w) (ExecFloat.Binary.fma w (d64 W.wC5) (d64 W.V.E.wC3)) z
  (tp, tm, e2 + o, e2 - o)

/-- `cosh` on `a < 26`. -/
def h2ChF (W : H2Words) (a : Binary64) : Binary64 :=
  let r := h2KerF W a
  let S := r.1 + r.2.1
  let Sl := r.2.1 - (S - r.1)
  S + ExecFloat.Binary.fma r.1 r.2.2.1 (ExecFloat.Binary.fma r.2.1 r.2.2.2 Sl)

/-- `sinh` on `1/2 ≤ a < 26`. -/
def h2ShF (W : H2Words) (a : Binary64) : Binary64 :=
  let r := h2KerF W a
  let D := r.1 - r.2.1
  let Dl := (r.1 - D) - r.2.1
  D + ExecFloat.Binary.fma r.1 r.2.2.1 (ExecFloat.Binary.fma (-r.2.1) r.2.2.2 Dl)

/-- `sinh`'s polynomial `S3 + w·(S5 + … + w·S13)`. -/
def h2ShP (W : H2Words) (w : Binary64) : Binary64 :=
  let p11 := ExecFloat.Binary.fma w (d64 W.wS13) (d64 W.wS11)
  let p9 := ExecFloat.Binary.fma w p11 (d64 W.wS9)
  let p7 := ExecFloat.Binary.fma w p9 (d64 W.wS7)
  let p5 := ExecFloat.Binary.fma w p7 (d64 W.wS5)
  ExecFloat.Binary.fma w p5 (d64 W.wS3)

/-- `sinh` on `2^-27 ≤ a < 1/2`. -/
def h2ShPolyF (W : H2Words) (a : Binary64) : Binary64 :=
  let w := a * a
  ExecFloat.Binary.fma (a * w) (h2ShP W w) a

/-- The numerator `P0 + w·(P1 + w·(P2 + w·P3))` of `tanh`'s approximant. -/
def h2ThN (W : H2Words) (w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d64 W.wP3) (d64 W.wP2))
    (d64 W.wP1)) (d64 W.wP0)

/-- The denominator `1 + w·(D1 + … + w·D4)`. -/
def h2ThD (W : H2Words) (w : Binary64) : Binary64 :=
  let d3 := ExecFloat.Binary.fma w (d64 W.wD4) (d64 W.wD3)
  let d2 := ExecFloat.Binary.fma w d3 (d64 W.wD2)
  let d1 := ExecFloat.Binary.fma w d2 (d64 W.wD1)
  ExecFloat.Binary.fma w d1 (d64 wOne64)

/-- `tanh` on `2^-27 ≤ a < 9/16`. -/
def h2ThPadeF (W : H2Words) (a : Binary64) : Binary64 :=
  let w := a * a
  ExecFloat.Binary.fma (a * w) (h2ThN W w / h2ThD W w) a

/-- `tanh` on `9/16 ≤ a < 19`. -/
def h2ThExpF (W : H2Words) (a : Binary64) : Binary64 :=
  let x := a + a
  let s := ExecFloat.Binary.fma x (d64 W.V.wInv) (d64 wSH52)
  let z := efP1Z W.V x s
  let t := p1TF W.V.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  let d := ExecFloat.Binary.fma t (z * efP1Q W.V.E z) (t + d64 wOne64)
  d64 wOne64 - d64 wTwo64 / d

/-- `cosh`: the path below `26`, `f0` elsewhere. -/
def h2CoshG (mid f0 : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if ax.toNat < w26B.toNat then mid (ExecFloat.Binary.ofNatBits ax.toNat) else f0 x

/-- `sinh` and `tanh`: `f0` below `2^-27`, `lo` below the word `wm`, `hi` below the word `wh`, `f0`
from it up; the sign of `x` put back on the paths. -/
def h2OddG (wm wh : BitVec 64) (lo hi f0 : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wLo27.toNat then f0 x
  else if ax.toNat < wh.toNat then
    let r := if ax.toNat < wm.toNat then lo (ExecFloat.Binary.ofNatBits ax.toNat)
      else hi (ExecFloat.Binary.ofNatBits ax.toNat)
    if ux.toNat < (0x8000000000000000#64).toNat then r else -r
  else f0 x

/-! ## The programs -/

/-- The table entry `2^k·T[j]` for the word on top of the context. -/
def h2TabIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.u64 :: Γ) .f64 :=
  .ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 0) 8) 52))

/-- The kernel on `a` on top of the context: the tuple `(tp, tm, pp, pm)`. -/
def h2KerIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  -- s: [s, a]
  .note (.rem "\nReduction: n = round(256*a/log 2), z ~ a - n*log(2)/256. s = a*INV + 1.5*2^52") <|
  .note (.rem "holds n in the low bits of its word.") <|
  .let_ "s" (.fma64 (v# 0) (.f64 W.V.wInv) (.f64 wSH52))
  -- n: [n, s, a]
  (.let_ "n" (.sub64 (v# 0) (.f64 wSH52))
  -- zh: [zh, n, s, a]
  (.let_ "zh" (.fma64 (.neg64 (v# 0)) (.f64 W.V.wL2H) (v# 2))
  -- z: [z, zh, n, s, a]
  (.let_ "z" (.fma64 (.neg64 (v# 1)) (.f64 W.V.wL2L) (v# 0))
  -- sb: [sb, z, zh, n, s, a]
  (.let_ "sb" (.bits64 (v# 3))
  -- wp: [wp, sb, z, …]
  (.note (.rem "\ntp = 2^(k-1)*T[j] ~ leading part of e^a/2 for n = 256*k + j; tm the same for") <|
   .note (.rem "-n.") <|
   .let_ "wp" (.isub (v# 0) (.word 256#64))
  -- tp: [tp, wp, sb, z, …]
  (.let_ "tp" (h2TabIR W.V.T)
  -- wm: [wm, tp, wp, sb, z, …]
  (.let_ "wm" (.isub (.word wKM) (v# 2))
  -- tm: [tm, wm, tp, wp, sb, z, …]
  (.let_ "tm" (h2TabIR W.V.T)
  -- w: [w, tm, wm, tp, wp, sb, z, …]
  (.note (.rem "\npp ~ e^z - 1 and pm ~ e^-z - 1 from the even part e2 and the odd part o.") <|
   .let_ "w" (.mul64 (v# 5) (v# 5))
  -- e2: [e2, w, tm, wm, tp, wp, sb, z, …]
  (.let_ "e2" (.mul64 (v# 0) (.fma64 (v# 0) (.f64 W.V.E.wC4) (.f64 W.V.E.wC2)))
  -- o: [o, e2, w, tm, wm, tp, wp, sb, z, …]
  (.let_ "o" (.fma64 (.mul64 (v# 7) (v# 1)) (.fma64 (v# 1) (.f64 W.wC5) (.f64 W.V.E.wC3)) (v# 7))
    (.tcons (v# 5) (.tcons (v# 3) (.tcons (.add64 (v# 1) (v# 0))
      (.tcons (.sub64 (v# 1) (v# 0)) .tnil)))))))))))))))

/-- `cosh`'s path on `a` on top of the context. -/
def h2ChIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [pm, pp, tm, tp, a, …]
  .note (.rem "cosh a = tp*(1 + pp) + tm*(1 + pm): S + Sl = tp + tm (Fast2Sum, tp >= tm).") <|
  .unpack (names := ["tp", "tm", "pp", "pm"]) (h2KerIR W)
  -- S: [S, pm, pp, tm, tp, …]
  (.let_ "S" (.add64 (v# 3) (v# 2))
  -- Sl: [Sl, S, pm, pp, tm, tp, …]
  (.let_ "Sl" (.sub64 (v# 3) (.sub64 (v# 0) (v# 4)))
    (.add64 (v# 1) (.fma64 (v# 5) (v# 3) (.fma64 (v# 4) (v# 2) (v# 0))))))

/-- `sinh`'s exp path on `a` on top of the context. -/
def h2ShIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [pm, pp, tm, tp, a, …]
  .note (.rem "1/2 <= a < 26: sinh a = tp*(1 + pp) - tm*(1 + pm), with D + Dl = tp - tm") <|
  .note (.rem "exactly.") <|
  .unpack (names := ["tp", "tm", "pp", "pm"]) (h2KerIR W)
  -- D: [D, pm, pp, tm, tp, …]
  (.let_ "D" (.sub64 (v# 3) (v# 2))
  -- Dl: [Dl, D, pm, pp, tm, tp, …]
  (.let_ "Dl" (.sub64 (.sub64 (v# 4) (v# 0)) (v# 3))
    (.add64 (v# 1) (.fma64 (v# 5) (v# 3) (.fma64 (.neg64 (v# 4)) (v# 2) (v# 0))))))

/-- `sinh`'s polynomial path on `a` on top of the context. -/
def h2ShPolyIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- w: [w, a, …]
  .note (.rem "2^-27 <= a < 1/2: sinh a = a + a^3*P(w), w = a*a, Taylor terms up to a^13.") <|
  .let_ "w" (.mul64 (v# 0) (v# 0))
  (.fma64 (.mul64 (v# 1) (v# 0))
    (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0)
      (.f64 W.wS13) (.f64 W.wS11)) (.f64 W.wS9)) (.f64 W.wS7)) (.f64 W.wS5)) (.f64 W.wS3))
    (v# 1))

/-- `tanh`'s Padé path on `a` on top of the context. -/
def h2ThPadeIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- w: [w, a, …]
  .note (.rem "2^-27 <= a < 9/16: tanh a = a + a*w*N(w)/D(w), w = a*a, a Pade approximant.") <|
  .let_ "w" (.mul64 (v# 0) (v# 0))
  (.fma64 (.mul64 (v# 1) (v# 0))
    (.div64
      (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 W.wP3) (.f64 W.wP2)) (.f64 W.wP1))
        (.f64 W.wP0))
      (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 W.wD4) (.f64 W.wD3))
        (.f64 W.wD2)) (.f64 W.wD1)) (.f64 wOne64)))
    (v# 1))

/-- `tanh`'s exp path on `a` on top of the context. -/
def h2ThExpIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- x: [x, a, …]
  .note (.rem "9/16 <= a < 19: tanh a = 1 - 2/(e^(2a) + 1), with the table-based exp of x = 2a.") <|
  .let_ "x" (.add64 (v# 0) (v# 0))
  -- s: [s, x, …]
  (.let_ "s" (.fma64 (v# 0) (.f64 W.V.wInv) (.f64 wSH52))
  -- n: [n, s, x, …]
  (.note (.rem "Reduction: x = n*log(2)/256 + z.") <|
   .let_ "n" (.sub64 (v# 0) (.f64 wSH52))
  -- zh: [zh, n, s, x, …]
  (.let_ "zh" (.fma64 (.neg64 (v# 0)) (.f64 W.V.wL2H) (v# 2))
  -- z: [z, zh, n, s, x, …]
  (.let_ "z" (.fma64 (.neg64 (v# 1)) (.f64 W.V.wL2L) (v# 0))
  -- sb: [sb, z, zh, n, s, x, …]
  (.let_ "sb" (.bits64 (v# 3))
  -- t: [t, sb, z, …]
  (.note (.rem "t ~ 2^(n/256) from the table, q the polynomial (e^z - 1)/z; d ~ e^x + 1.") <|
   .let_ "t" (h2TabIR W.V.T)
  -- q: [q, t, sb, z, …]
  (.let_ "q" (.fma64 (v# 2)
      (.fma64 (v# 2) (.fma64 (v# 2) (.f64 W.V.E.wC4) (.f64 W.V.E.wC3)) (.f64 W.V.E.wC2))
      (.f64 wOne64))
  -- d: [d, q, t, sb, z, …]
  (.let_ "d" (.fma64 (v# 1) (.mul64 (v# 3) (v# 0)) (.add64 (v# 1) (.f64 wOne64)))
    (.sub64 (.f64 wOne64) (.div64 (.f64 wTwo64) (v# 0)))))))))))

/-- `f0`'s program as a cold call on `x`, the variable `i` of the context. -/
def h2SlowIR (name : String) (f0 : Exp [.f64] .f64) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) name .cold f0 (.tcons x .tnil)

/-- `cosh`'s program around the path (on `a` on top of `[x]`) and `f0`. -/
def h2CoshIR (mid : Exp [.f64, .f64] .f64) (slow : String) (f0 : Exp [.f64] .f64) :
    Exp [.f64] .f64 :=
  .note (.rem "|x| < 26: the fast path on a = |x|; all other inputs go to the slow function.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w26B))
    (.let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) mid)
    (h2SlowIR slow f0 (v# 0))

/-- `sinh`'s and `tanh`'s program around the paths (on `a` on top of `[ax, ux, x]`) and `f0`. -/
def h2OddIR (wm wh : BitVec 64) (lo hi : Exp [.f64, .u64, .u64, .f64] .f64) (slow : String)
    (f0 : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Compute on a = |x|; the sign of x is restored at the end.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "Below 2^-27 and from the upper bound on, the slow function; in between one of") <|
   .note (.rem "the two fast paths.") <|
   .ite (.ult (v# 0) (.word wLo27)) (h2SlowIR slow f0 (v# 2))
    (.ite (.ult (v# 0) (.word wh))
      -- [r, ax, ux, x]
      (.let_ "r" (.ite (.ult (v# 0) (.word wm)) (.let_ "a" (.ofBits64 (v# 0)) lo)
          (.let_ "a" (.ofBits64 (v# 0)) hi))
        (.ite (.ult (v# 2) (.word 0x8000000000000000#64)) (v# 0) (.neg64 (v# 0))))
      (h2SlowIR slow f0 (v# 2)))))

/-! ## The programs against the models -/

theorem h2KerIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (h2KerIR W).evalP pool (.cons a ρ) =
      ((h2KerF W a).1, (h2KerF W a).2.1, (h2KerF W a).2.2.1, (h2KerF W a).2.2.2, ()) := by
  simp only [h2KerIR, h2TabIR, Exp.evalP, Env.get]
  rfl

theorem h2ChIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2ChIR W).evalP pool (.cons a ρ) = h2ChF W a := by
  simp only [h2ChIR, Exp.evalP, h2KerIR_eval, Env.pushT, List.reverseAux, Env.get]
  rfl

theorem h2ShIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2ShIR W).evalP pool (.cons a ρ) = h2ShF W a := by
  simp only [h2ShIR, Exp.evalP, h2KerIR_eval, Env.pushT, List.reverseAux, Env.get]
  rfl

theorem h2ShPolyIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2ShPolyIR W).evalP pool (.cons a ρ) = h2ShPolyF W a := by
  simp only [h2ShPolyIR, Exp.evalP, Env.get]
  rfl

theorem h2ThPadeIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2ThPadeIR W).evalP pool (.cons a ρ) = h2ThPadeF W a := by
  simp only [h2ThPadeIR, Exp.evalP, Env.get]
  rfl

theorem h2ThExpIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2ThExpIR W).evalP pool (.cons a ρ) = h2ThExpF W a := by
  simp only [h2ThExpIR, h2TabIR, Exp.evalP, Env.get]
  rfl

theorem h2CoshIR_eval {mid : Exp [.f64, .f64] .f64} {midF : Binary64 → Binary64}
    (hm : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.f64]),
      mid.evalP pool (.cons a ρ) = midF a) (slow : String) (f0 : Fn1D) (x : Binary64) :
    (h2CoshIR mid slow f0.body).eval (.cons x .nil) = h2CoshG midF f0.run x := by
  unfold h2CoshIR h2CoshG h2SlowIR Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq, hm]
  rfl

theorem h2OddIR_eval {wm wh : BitVec 64} {lo hi : Exp [.f64, .u64, .u64, .f64] .f64}
    {loF hiF : Binary64 → Binary64}
    (hl : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      lo.evalP pool (.cons a ρ) = loF a)
    (hh : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      hi.evalP pool (.cons a ρ) = hiF a) (slow : String) (f0 : Fn1D) (x : Binary64) :
    (h2OddIR wm wh lo hi slow f0.body).eval (.cons x .nil) = h2OddG wm wh loF hiF f0.run x := by
  unfold h2OddIR h2OddG h2SlowIR Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq, hl, hh]
  rfl

/-! ## The functions -/

/-- The C name of the call off the paths: `mathri_f_p2` calls `mathri_f_p2_slow`. -/
def h2Slow (name : String) : String := (name.drop 7).toString ++ "_slow"

/-- `cosh_p2`, with `f0` off the path. -/
def h2CoshFn (W : H2Words) (f0 : Fn1D) (name : String) : Fn1D :=
  ⟨name, h2CoshIR (h2ChIR W) (h2Slow name) f0.body⟩

theorem h2CoshFn_run (W : H2Words) (f0 : Fn1D) (name : String) (x : Binary64) :
    (h2CoshFn W f0 name).run x = h2CoshG (h2ChF W) f0.run x :=
  h2CoshIR_eval (fun pool a ρ => h2ChIR_eval W pool a ρ) _ f0 x

/-- `sinh_p2`, with `f0` off the paths. -/
def h2SinhFn (W : H2Words) (f0 : Fn1D) (name : String) : Fn1D :=
  ⟨name, h2OddIR wHalfB w26B (h2ShPolyIR W) (h2ShIR W) (h2Slow name) f0.body⟩

theorem h2SinhFn_run (W : H2Words) (f0 : Fn1D) (name : String) (x : Binary64) :
    (h2SinhFn W f0 name).run x = h2OddG wHalfB w26B (h2ShPolyF W) (h2ShF W) f0.run x :=
  h2OddIR_eval (fun pool a ρ => h2ShPolyIR_eval W pool a ρ) (fun pool a ρ => h2ShIR_eval W pool a ρ)
    _ f0 x

/-- `tanh_p2`, with `f0` off the paths. -/
def h2TanhFn (W : H2Words) (f0 : Fn1D) (name : String) : Fn1D :=
  ⟨name, h2OddIR w916B w19B (h2ThPadeIR W) (h2ThExpIR W) (h2Slow name) f0.body⟩

theorem h2TanhFn_run (W : H2Words) (f0 : Fn1D) (name : String) (x : Binary64) :
    (h2TanhFn W f0 name).run x = h2OddG w916B w19B (h2ThPadeF W) (h2ThExpF W) f0.run x :=
  h2OddIR_eval (fun pool a ρ => h2ThPadeIR_eval W pool a ρ)
    (fun pool a ρ => h2ThExpIR_eval W pool a ρ) _ f0 x

end Mathri.Sinh
