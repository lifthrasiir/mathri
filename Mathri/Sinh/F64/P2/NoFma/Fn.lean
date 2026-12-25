/-
The binary64 `cosh_p2`, `sinh_p2` and `tanh_p2` without FMA as MathriIR programs, and their Lean
models: the programs of `Mathri.Sinh.F64.P2.Fn` with a product and a sum for each FMA, on the
FMA-free reduction of `exp_p1` (`Mathri.Exp.efP1nZ`, a 30-bit `L2H`).

The kernel on `a = |x|`, `0 ≤ a < 26` (`h2nKerF`):

    s  = a·INV + SH;  n = s - SH                       two roundings: |256·a/log 2 - n| ≤ 1/2 + 2^-29
    z  = (a - n·L2H) - n·L2L                           the first two operations exact
    tp, tm                                             as with FMA, from the word of s
    w  = z·z;  e2 = w·(w·C4 + C2);  o = (z·w)·(w·C5 + C3) + z
    pp = e2 + o,  pm = e2 - o

The paths:

    cosh, a < 26:          S = tp + tm,  Sl = tm - (S - tp)
                           y = S + (tp·pp + (tm·pm + Sl))
    sinh, 1/2 ≤ a < 26:    D = tp - tm,  Dl = (tp - D) - tm
                           y = D + (tp·pp + (Dl - tm·pm))
    sinh, 2^-27 ≤ a < 1/2: w = a·a,  P = S3 + w·(S5 + … + w·S13) by products and sums,
                           y = (a·w)·P + a
    tanh, 2^-27 ≤ a < 9/16: N and D as with FMA by products and sums,  y = (a·w)·(N/D) + a
    tanh, 9/16 ≤ a < 19:   E = `exp_p1` without FMA on 2a (`Mathri.Exp.efP1nFast`),
                           y = 1 - 2/(E + 1)

Elsewhere each runs the program `f0` it is given, `p0` without FMA in practice, through the shells
of the FMA programs (`h2CoshIR`, `h2OddIR`). No program has an FMA.
-/
module

public import Mathri.Sinh.F64.P2.Fn
public import Mathri.Exp.F64.P1.NoFma.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 wOne64)

/-! ## The Lean model -/

/-- The kernel on `a` without FMA: `(tp, tm, pp, pm)`. -/
def h2nKerF (W : H2Words) (a : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let s := a * d64 W.V.wInv + d64 wSH52
  let z := efP1nZ W.V a
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let tp := p1TF W.V.T (sb - 256#64)
  let tm := p1TF W.V.T (wKM - sb)
  let w := z * z
  let e2 := w * (w * d64 W.V.E.wC4 + d64 W.V.E.wC2)
  let o := (z * w) * (w * d64 W.wC5 + d64 W.V.E.wC3) + z
  (tp, tm, e2 + o, e2 - o)

/-- `cosh` on `a < 26`. -/
def h2nChF (W : H2Words) (a : Binary64) : Binary64 :=
  let r := h2nKerF W a
  let S := r.1 + r.2.1
  let Sl := r.2.1 - (S - r.1)
  S + (r.1 * r.2.2.1 + (r.2.1 * r.2.2.2 + Sl))

/-- `sinh` on `1/2 ≤ a < 26`. -/
def h2nShF (W : H2Words) (a : Binary64) : Binary64 :=
  let r := h2nKerF W a
  let D := r.1 - r.2.1
  let Dl := (r.1 - D) - r.2.1
  D + (r.1 * r.2.2.1 + (Dl - r.2.1 * r.2.2.2))

/-- `sinh`'s polynomial `S3 + w·(S5 + … + w·S13)` by products and sums. -/
def h2nShP (W : H2Words) (w : Binary64) : Binary64 :=
  let p11 := w * d64 W.wS13 + d64 W.wS11
  let p9 := w * p11 + d64 W.wS9
  let p7 := w * p9 + d64 W.wS7
  let p5 := w * p7 + d64 W.wS5
  w * p5 + d64 W.wS3

/-- `sinh` on `2^-27 ≤ a < 1/2`. -/
def h2nShPolyF (W : H2Words) (a : Binary64) : Binary64 :=
  let w := a * a
  (a * w) * h2nShP W w + a

/-- The numerator `P0 + w·(P1 + w·(P2 + w·P3))` of `tanh`'s approximant. -/
def h2nThN (W : H2Words) (w : Binary64) : Binary64 :=
  w * (w * (w * d64 W.wP3 + d64 W.wP2) + d64 W.wP1) + d64 W.wP0

/-- The denominator `1 + w·(D1 + … + w·D4)`. -/
def h2nThD (W : H2Words) (w : Binary64) : Binary64 :=
  w * (w * (w * (w * d64 W.wD4 + d64 W.wD3) + d64 W.wD2) + d64 W.wD1) + d64 wOne64

/-- `tanh` on `2^-27 ≤ a < 9/16`. -/
def h2nThPadeF (W : H2Words) (a : Binary64) : Binary64 :=
  let w := a * a
  (a * w) * (h2nThN W w / h2nThD W w) + a

/-- `tanh` on `9/16 ≤ a < 19`. -/
def h2nThExpF (W : H2Words) (a : Binary64) : Binary64 :=
  d64 wOne64 - d64 wTwo64 / (efP1nFast W.V (a + a) + d64 wOne64)

/-! ## The programs -/

/-- The kernel on `a` on top of the context: the tuple `(tp, tm, pp, pm)`. -/
def h2nKerIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  -- s: [s, a]
  .note (.rem "\nReduction: n = round(256*a/log 2), z ~ a - n*log(2)/256. s = a*INV + 1.5*2^52") <|
  .note (.rem "holds n in the low bits of its word.") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 W.V.wInv)) (.f64 wSH52))
  -- n: [n, s, a]
  (.let_ "n" (.sub64 (v# 0) (.f64 wSH52))
  -- z: [z, n, s, a]
  (.let_ "z" (.sub64 (.sub64 (v# 2) (.mul64 (v# 0) (.f64 W.V.wL2H))) (.mul64 (v# 0) (.f64 W.V.wL2L)))
  -- sb: [sb, z, n, s, a]
  (.let_ "sb" (.bits64 (v# 2))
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
  (.let_ "e2" (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 W.V.E.wC4)) (.f64 W.V.E.wC2)))
  -- o: [o, e2, w, tm, wm, tp, wp, sb, z, …]
  (.let_ "o" (.add64 (.mul64 (.mul64 (v# 7) (v# 1))
      (.add64 (.mul64 (v# 1) (.f64 W.wC5)) (.f64 W.V.E.wC3))) (v# 7))
    (.tcons (v# 5) (.tcons (v# 3) (.tcons (.add64 (v# 1) (v# 0))
      (.tcons (.sub64 (v# 1) (v# 0)) .tnil))))))))))))))

/-- `cosh`'s path on `a` on top of the context. -/
def h2nChIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [pm, pp, tm, tp, a, …]
  .note (.rem "cosh a = tp*(1 + pp) + tm*(1 + pm): S + Sl = tp + tm (Fast2Sum, tp >= tm).") <|
  .unpack (names := ["tp", "tm", "pp", "pm"]) (h2nKerIR W)
  -- S: [S, pm, pp, tm, tp, …]
  (.let_ "S" (.add64 (v# 3) (v# 2))
  -- Sl: [Sl, S, pm, pp, tm, tp, …]
  (.let_ "Sl" (.sub64 (v# 3) (.sub64 (v# 0) (v# 4)))
    (.add64 (v# 1) (.add64 (.mul64 (v# 5) (v# 3)) (.add64 (.mul64 (v# 4) (v# 2)) (v# 0))))))

/-- `sinh`'s exp path on `a` on top of the context. -/
def h2nShIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [pm, pp, tm, tp, a, …]
  .note (.rem "1/2 <= a < 26: sinh a = tp*(1 + pp) - tm*(1 + pm), with D + Dl = tp - tm") <|
  .note (.rem "exactly.") <|
  .unpack (names := ["tp", "tm", "pp", "pm"]) (h2nKerIR W)
  -- D: [D, pm, pp, tm, tp, …]
  (.let_ "D" (.sub64 (v# 3) (v# 2))
  -- Dl: [Dl, D, pm, pp, tm, tp, …]
  (.let_ "Dl" (.sub64 (.sub64 (v# 4) (v# 0)) (v# 3))
    (.add64 (v# 1) (.add64 (.mul64 (v# 5) (v# 3)) (.sub64 (v# 0) (.mul64 (v# 4) (v# 2)))))))

/-- `sinh`'s polynomial path on `a` on top of the context. -/
def h2nShPolyIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- w: [w, a, …]
  .note (.rem "2^-27 <= a < 1/2: sinh a = a + a^3*P(w), w = a*a, Taylor terms up to a^13.") <|
  .let_ "w" (.mul64 (v# 0) (v# 0))
  (.add64 (.mul64 (.mul64 (v# 1) (v# 0))
    (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0)
      (.add64 (.mul64 (v# 0) (.f64 W.wS13)) (.f64 W.wS11))) (.f64 W.wS9))) (.f64 W.wS7)))
        (.f64 W.wS5))) (.f64 W.wS3)))
    (v# 1))

/-- `tanh`'s Padé path on `a` on top of the context. -/
def h2nThPadeIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- w: [w, a, …]
  .note (.rem "2^-27 <= a < 9/16: tanh a = a + a*w*N(w)/D(w), w = a*a, a Pade approximant.") <|
  .let_ "w" (.mul64 (v# 0) (v# 0))
  (.add64 (.mul64 (.mul64 (v# 1) (v# 0))
    (.div64
      (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 W.wP3))
        (.f64 W.wP2))) (.f64 W.wP1))) (.f64 W.wP0))
      (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64
        (.mul64 (v# 0) (.f64 W.wD4)) (.f64 W.wD3))) (.f64 W.wD2))) (.f64 W.wD1))) (.f64 wOne64))))
    (v# 1))

/-- `tanh`'s exp path on `a` on top of the context. -/
def h2nThExpIR (W : H2Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- x: [x, a, …]
  .note (.rem "9/16 <= a < 19: tanh a = 1 - 2/(e^(2a) + 1), with the table-based exp of x = 2a.") <|
  .let_ "x" (.add64 (v# 0) (v# 0))
  -- E: [E, x, a, …]
  (.let_ "E" (efP1nFastIR W.V)
    (.sub64 (.f64 wOne64) (.div64 (.f64 wTwo64) (.add64 (v# 0) (.f64 wOne64)))))

/-! ## The programs against the models -/

theorem h2nKerIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (h2nKerIR W).evalP pool (.cons a ρ) =
      ((h2nKerF W a).1, (h2nKerF W a).2.1, (h2nKerF W a).2.2.1, (h2nKerF W a).2.2.2, ()) := by
  simp only [h2nKerIR, h2TabIR, Exp.evalP, Env.get]
  rfl

theorem h2nChIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2nChIR W).evalP pool (.cons a ρ) = h2nChF W a := by
  simp only [h2nChIR, Exp.evalP, h2nKerIR_eval, Env.pushT, List.reverseAux, Env.get]
  rfl

theorem h2nShIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2nShIR W).evalP pool (.cons a ρ) = h2nShF W a := by
  simp only [h2nShIR, Exp.evalP, h2nKerIR_eval, Env.pushT, List.reverseAux, Env.get]
  rfl

theorem h2nShPolyIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2nShPolyIR W).evalP pool (.cons a ρ) = h2nShPolyF W a := by
  simp only [h2nShPolyIR, Exp.evalP, Env.get]
  rfl

theorem h2nThPadeIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2nThPadeIR W).evalP pool (.cons a ρ) = h2nThPadeF W a := by
  simp only [h2nThPadeIR, Exp.evalP, Env.get]
  rfl

theorem h2nThExpIR_eval (W : H2Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (h2nThExpIR W).evalP pool (.cons a ρ) = h2nThExpF W a := by
  simp only [h2nThExpIR, efP1nFastIR, Exp.evalP, Env.get]
  rfl

/-! ## The functions -/

/-- The cold call to `f0`: `<f>_p2_nf_slow`, apart from the FMA program's `<f>_p2_slow`. -/
def h2nSlow (name : String) : String := (name.drop 7).toString ++ "_nf_slow"

/-- `cosh_p2` without FMA, with `f0` off the path. -/
def h2nCoshFn (W : H2Words) (f0 : Fn1D) (name : String) : Fn1D :=
  ⟨name, h2CoshIR (h2nChIR W) (h2nSlow name) f0.body⟩

theorem h2nCoshFn_run (W : H2Words) (f0 : Fn1D) (name : String) (x : Binary64) :
    (h2nCoshFn W f0 name).run x = h2CoshG (h2nChF W) f0.run x :=
  h2CoshIR_eval (fun pool a ρ => h2nChIR_eval W pool a ρ) _ f0 x

/-- `sinh_p2` without FMA, with `f0` off the paths. -/
def h2nSinhFn (W : H2Words) (f0 : Fn1D) (name : String) : Fn1D :=
  ⟨name, h2OddIR wHalfB w26B (h2nShPolyIR W) (h2nShIR W) (h2nSlow name) f0.body⟩

theorem h2nSinhFn_run (W : H2Words) (f0 : Fn1D) (name : String) (x : Binary64) :
    (h2nSinhFn W f0 name).run x = h2OddG wHalfB w26B (h2nShPolyF W) (h2nShF W) f0.run x :=
  h2OddIR_eval (fun pool a ρ => h2nShPolyIR_eval W pool a ρ)
    (fun pool a ρ => h2nShIR_eval W pool a ρ) _ f0 x

/-- `tanh_p2` without FMA, with `f0` off the paths. -/
def h2nTanhFn (W : H2Words) (f0 : Fn1D) (name : String) : Fn1D :=
  ⟨name, h2OddIR w916B w19B (h2nThPadeIR W) (h2nThExpIR W) (h2nSlow name) f0.body⟩

theorem h2nTanhFn_run (W : H2Words) (f0 : Fn1D) (name : String) (x : Binary64) :
    (h2nTanhFn W f0 name).run x = h2OddG w916B w19B (h2nThPadeF W) (h2nThExpF W) f0.run x :=
  h2OddIR_eval (fun pool a ρ => h2nThPadeIR_eval W pool a ρ)
    (fun pool a ρ => h2nThExpIR_eval W pool a ρ) _ f0 x

end Mathri.Sinh
