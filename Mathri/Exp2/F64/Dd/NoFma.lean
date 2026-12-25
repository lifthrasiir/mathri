/-
**The FMA-free `ddExp2` and its roundings** (`ddExp2N`, `ddRoundWN`, `ddRoundInWN`), for the
FMA-free ladders of `rootn`, `compoundn` and the `pow` family. The same shifter,
tables, coefficients and tests as `Mathri.Exp2.ddExp2`, `ddRoundW`, `ddRoundInW`, with every FMA
replaced:

* the exact error terms `fma(a, b, -RN(ab))` of `rh·h`, `T0h·T1h` and `th·oh` by Dekker's product
  `dkP` (the same value);
* the other FMAs (the series' Horner steps, `pl2`, `ol2 = oh·(cl + cl²/2) + ol`) by a product and
  a sum: one more rounding each, of terms at most `2^-60` relative.

`Mathri.Exp2.F64.Dd.NoFma.Spec` proves `ddExp2_spec`'s, `ddRound_spec`'s and `ddRoundIn_spec`'s
statements for them (measured: `2^-96.1` relative, as with FMA).
-/
module

public import Mathri.Exp2.F64.Dd.Fn
public import Mathri.Log2.F64.Dd.NoFma

@[expose] public section

namespace Mathri.Exp2


open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (DdWords)

/-! ## The Lean models -/

/-- **`2^(Xh + Xl)`** as `(Rh, Rl, sb)`, without FMA. -/
noncomputable def ddExp2N (E : E64Words) (Q : DdWords) (Xh Xl : Binary64) :
    Binary64 × Binary64 × BitVec 64 :=
  let s := Xh + d64 wSH64
  let kd := s - d64 wSH64
  let sb := word64 s
  let rh0 := Xh - kd
  let rh := rh0 + Xl
  let bb := rh - rh0
  let rl := (rh0 - (rh - bb)) + (Xl - bb)
  let t := ((d64 Q.e6 * rh + d64 Q.e5) * rh + d64 Q.e4) * rh + d64 Q.e3
  let s2 := ddStepN (d64 Q.e2h) (d64 Q.e2l) rh t (d64 0)
  let s1 := ddStepN (d64 Q.e1h) (d64 Q.e1l) rh s2.1 s2.2
  let ph := rh * s1.1
  let pl := dkP rh s1.1 ph
  let pl2 := rh * s1.2 + pl
  let oh := d64 wOne64 + ph
  let oe := (d64 wOne64 - oh) + ph
  let ol := oe + pl2
  let cl0 := rl * d64 Q.e1h
  let ol2 := oh * (cl0 * d64 0x3fe0000000000000 * cl0 + cl0) + ol
  let t0h := tabF E.T0h (sb >>> 6)
  let t0l := tabF E.T0l (sb >>> 6)
  let t1h := tabF E.T1h sb
  let t1l := tabF E.T1l sb
  let th := t0h * t1h
  let tl := dkP t0h t1h th + (t0h * t1l + t0l * t1h)
  let Rh := th * oh
  (Rh, dkP th oh Rh + (th * ol2 + tl * oh), sb)

/-- The test and the word of `ddRoundW` on `k = (Rh, Rl, sb)`, generic in `k`. -/
noncomputable def ddRndK (k : Binary64 × Binary64 × BitVec 64) (w : Binary64) : BitVec 64 :=
  let eps := k.1 * w
  let lb := k.1 + (k.2.1 - eps)
  let ub := k.1 + (k.2.1 + eps)
  if decide (word64 ub = word64 lb) then word64 lb + ((k.2.2 >>> 12) <<< 52) else wUnd

/-- The test and the word of `ddRoundInW` on `k = (Rh, Rl, sb)`, generic in `k`. -/
noncomputable def ddRndInK (k : Binary64 × Binary64 × BitVec 64) (w : Binary64) : BitVec 64 :=
  let eps := k.1 * w
  let y := k.1 + k.2.1
  let d := (k.1 - y) + k.2.1
  if decide (eps < absF d) then word64 y + ((k.2.2 >>> 12) <<< 52) - (word64 d >>> 63)
  else wUnd

/-- **The FMA-free mid path's word for `cr`**: `RN(2^X)`, or `wUnd`. -/
noncomputable def ddRoundWN (E : E64Words) (Q : DdWords) (Xh Xl w : Binary64) : BitVec 64 :=
  if decide (d64 wM1021 < Xh) then
    if decide (Xh < d64 wDd1022) then ddRndK (ddExp2N E Q Xh Xl) w else wUnd
  else wUnd

/-- **The FMA-free mid path's word for `_in`**: the lower end `L` of `[L, L⁺] ∋ 2^X`, or
`wUnd`. -/
noncomputable def ddRoundInWN (E : E64Words) (Q : DdWords) (Xh Xl w : Binary64) : BitVec 64 :=
  if decide (d64 wM1021 < Xh) then
    if decide (Xh < d64 wDd1022) then ddRndInK (ddExp2N E Q Xh Xl) w else wUnd
  else wUnd

/-! ## The programs -/

/-- **`ddExp2N`** on `[Xh, Xl]`: the tuple `(Rh, Rl, sb)`. -/
def ddExp2NIR (E : E64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  -- s: [Xh, Xl]
  .note (.rem "2^(Xh + Xl) as (Rh + Rl) * 2^floor(k/4096): adding the big") <|
  .note (.rem "constant gives k = about 4096*Xh in the low bits of sb.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH64))
  -- kd: [s, Xh, Xl]
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH64))
  -- sb: [kd, s, Xh, Xl]
  (.let_ "sb" (.bits64 (v# 1))
  -- rh0: [sb, kd, s, Xh, Xl]
  (.note (.rem "rh + rl = Xh - k/4096 + Xl, the reduced argument as a double-double.") <|
    .let_ "rh0" (.sub64 (v# 3) (v# 1))
  -- rh: [rh0, sb, kd, s, Xh, Xl]
  (.let_ "rh" (.add64 (v# 0) (v# 5))
  -- bb: [rh, rh0, sb, kd, s, Xh, Xl]
  (.let_ "bb" (.sub64 (v# 0) (v# 1))
  -- rl: [bb, rh, rh0, sb, kd, s, Xh, Xl]
  (.let_ "rl" (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 7) (v# 0)))
  -- t: [rl, bb, rh, rh0, sb, …]
  (.note (.rem "Series of e^(rh*ln 2): a polynomial tail t, then") <|
    .note (.rem "two double-double Horner steps (h2 + l2, h1 + l1).") <|
    .let_ "t" (.add64 (.mul64 (.add64 (.mul64 (.add64 (.mul64 (.f64 Q.e6) (v# 2)) (.f64 Q.e5)) (v# 2))
      (.f64 Q.e4)) (v# 2)) (.f64 Q.e3))
  -- l0: [t, rl, bb, rh, …]
  (.let_ "l0" (.f64 0)
  -- [l0, t, rl, bb, rh, …]: `rh` at 2, then 4, below the pair
  (.unpack (names := ["h2", "l2"]) (ddStepNIR Q.e2h Q.e2l (.succ (.succ .zero)))
  (.unpack (names := ["h1", "l1"]) (ddStepNIR Q.e1h Q.e1l (.succ (.succ (.succ (.succ .zero)))))
  -- ph: [l1, h1, l2, h2, l0, t, rl(6), bb, rh(8), rh0, sb(10), kd, s, Xh, Xl]
  (.note (.rem "(ph, pl) = rh * h1 exactly; oh + ol = 1 + rh*(h1 + l1).") <|
    .let_ "ph" (.mul64 (v# 8) (v# 1))
  -- pl: [ph, l1, h1, …, rh(9)]
  (.let_ "pl" (dkPCall (v# 9) (v# 2) (v# 0))
  -- pl2: [pl, ph, l1, h1, …, rh(10)]
  (.let_ "pl2" (.add64 (.mul64 (v# 10) (v# 2)) (v# 0))
  -- oh: [pl2, pl, ph, …]
  (.let_ "oh" (.add64 (.f64 wOne64) (v# 2))
  -- oe: [oh, pl2, pl, ph, …]
  (.let_ "oe" (.add64 (.sub64 (.f64 wOne64) (v# 0)) (v# 3))
  -- ol: [oe, oh, pl2, …]
  (.let_ "ol" (.add64 (v# 0) (v# 2))
  -- cl0: [ol, oe, oh, pl2, pl, ph, l1, h1, l2, h2, l0, t, rl(12), …]
  (.note (.rem "Include the low part rl of the argument: ol2 = oh*(cl0 + cl0^2/2) + ol.") <|
    .let_ "cl0" (.mul64 (v# 12) (.f64 Q.e1h))
  -- ol2: [cl0, ol, oe, oh, …]
  (.let_ "ol2" (.add64
      (.mul64 (v# 3) (.add64 (.mul64 (.mul64 (v# 0) (.f64 0x3fe0000000000000)) (v# 0)) (v# 0)))
      (v# 1))
  -- t0h: [ol2, cl0, ol, oe, oh, pl2, pl, ph, l1, h1, l2, h2, l0, t, rl, bb, rh, rh0, sb(18)]
  (.note (.rem "2^(j/4096) as the product of the table entries for") <|
    .note (.rem "the high and low 6 bits of j, both double-doubles.") <|
    .let_ "t0h" (tabIR E.T0h (.shr (v# 18) 6))
  (.let_ "t0l" (tabIR E.T0l (.shr (v# 19) 6))
  (.let_ "t1h" (tabIR E.T1h (v# 20))
  (.let_ "t1l" (tabIR E.T1l (v# 21))
  -- th: [t1l, t1h, t0l, t0h, ol2, cl0, ol, oe, oh, …]
  (.let_ "th" (.mul64 (v# 3) (v# 1))
  -- tl: [th, t1l, t1h, t0l, t0h, …]
  (.let_ "tl" (.add64 (dkPCall (v# 4) (v# 2) (v# 0))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2))))
  -- Rh: [tl, th, t1l, t1h, t0l, t0h, ol2, cl0, ol, oe, oh(10), …]
  (.note (.rem "Result Rh + Rl = (th + tl) * (oh + ol2), and sb for the exponent.") <|
    .let_ "Rh" (.mul64 (v# 1) (v# 10))
  -- [Rh, tl, th, t1l, t1h, t0l, t0h, ol2(7), cl0, ol, oe, oh(11), …, sb(25)]
  (.tcons (v# 0)
    (.tcons (.add64 (dkPCall (v# 2) (v# 11) (v# 0))
      (.add64 (.mul64 (v# 2) (v# 7)) (.mul64 (v# 1) (v# 11))))
    (.tcons (v# 25) .tnil))))))))))))))))))))))))))))

/-- `ddRoundW`'s program around a program `e` of `(Rh, Rl, sb)`, on `[Xh, Xl, w]`. -/
def ddRoundGIR {Γ : List Ty} (e : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .u64])) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) .u64 :=
  .note (.rem "RN(2^(Xh + Xl)) as a word, or the undecided marker: decide") <|
  .note (.rem "when both ends Rh + (Rl -+ eps), eps = Rh*w, round alike.") <|
  .ite (.lt64 (.f64 wM1021) (v# 0))
    (.ite (.lt64 (v# 0) (.f64 wDd1022))
      (.unpack (names := ["Rh", "Rl", "sb"]) e
      -- eps: [sb, Rl, Rh, Xh, Xl, w]
      (.let_ "eps" (.mul64 (v# 2) (v# 5))
      -- lb: [eps, sb, Rl, Rh]
      (.let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 0)))
      -- ub: [lb, eps, sb, Rl, Rh]
      (.let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 1)))
      -- [ub, lb, eps, sb]
      (.ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1)))
        (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 3) 12) 52))
        (.word wUnd))))))
      (.word wUnd))
    (.word wUnd)

/-- `ddRoundInW`'s program around a program `e` of `(Rh, Rl, sb)`, on `[Xh, Xl, w]`. -/
def ddRoundInGIR {Γ : List Ty} (e : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .u64])) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) .u64 :=
  .note (.rem "Word of the lower end L of [L, next(L)] around 2^(Xh + Xl), or the") <|
  .note (.rem "undecided marker when the error d of y = Rh + Rl is within eps = Rh*w.") <|
  .ite (.lt64 (.f64 wM1021) (v# 0))
    (.ite (.lt64 (v# 0) (.f64 wDd1022))
      (.unpack (names := ["Rh", "Rl", "sb"]) e
      -- eps: [sb, Rl, Rh, Xh, Xl, w]
      (.let_ "eps" (.mul64 (v# 2) (v# 5))
      -- y: [eps, sb, Rl, Rh]
      (.let_ "y" (.add64 (v# 3) (v# 2))
      -- d: [y, eps, sb, Rl, Rh]
      (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))
      -- [d, y, eps, sb]
      (.ite (.lt64 (v# 2) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.isub (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 3) 12) 52)) (.shr (.bits64 (v# 0)) 63))
        (.word wUnd))))))
      (.word wUnd))
    (.word wUnd)

/-- **`ddRoundWN`** on `[Xh, Xl, w]`. -/
def ddRoundNIR (E : E64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) .u64 :=
  ddRoundGIR (ddExp2NIR E Q)

/-- **`ddRoundInWN`** on `[Xh, Xl, w]`. -/
def ddRoundInNIR (E : E64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) .u64 :=
  ddRoundInGIR (ddExp2NIR E Q)

/-! ## The programs compute the models -/

theorem ddExp2NIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl : Binary64) (ρ : Env Γ) :
    (ddExp2NIR E Q).evalP pool (.cons Xh (.cons Xl ρ)) =
      ((ddExp2N E Q Xh Xl).1, (ddExp2N E Q Xh Xl).2.1, (ddExp2N E Q Xh Xl).2.2, ()) := by
  simp only [ddExp2NIR, ddExp2N, ddStepNIR_eval, dkPCall_eval, tabIR, tabF, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux]

theorem ddRoundGIR_eval {Γ : List Ty}
    (e : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .u64])) (pool : Nat → Binary32)
    (Xh Xl w : Binary64) (ρ : Env Γ) (k : Binary64 × Binary64 × BitVec 64)
    (he : e.evalP pool (.cons Xh (.cons Xl (.cons w ρ))) = (k.1, k.2.1, k.2.2, ())) :
    (ddRoundGIR e).evalP pool (.cons Xh (.cons Xl (.cons w ρ))) =
      if decide (d64 wM1021 < Xh) then
        if decide (Xh < d64 wDd1022) then ddRndK k w else wUnd
      else wUnd := by
  simp only [ddRoundGIR, he, Exp.evalP, Env.get, Env.pushT, List.reverseAux]
  rfl

theorem ddRoundInGIR_eval {Γ : List Ty}
    (e : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64, .u64])) (pool : Nat → Binary32)
    (Xh Xl w : Binary64) (ρ : Env Γ) (k : Binary64 × Binary64 × BitVec 64)
    (he : e.evalP pool (.cons Xh (.cons Xl (.cons w ρ))) = (k.1, k.2.1, k.2.2, ())) :
    (ddRoundInGIR e).evalP pool (.cons Xh (.cons Xl (.cons w ρ))) =
      if decide (d64 wM1021 < Xh) then
        if decide (Xh < d64 wDd1022) then ddRndInK k w else wUnd
      else wUnd := by
  simp only [ddRoundInGIR, he, Exp.evalP, Env.get, Env.pushT, List.reverseAux]
  rfl

theorem ddRoundNIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl w : Binary64) (ρ : Env Γ) :
    (ddRoundNIR E Q).evalP pool (.cons Xh (.cons Xl (.cons w ρ))) = ddRoundWN E Q Xh Xl w :=
  ddRoundGIR_eval (ddExp2NIR E Q) pool Xh Xl w ρ (ddExp2N E Q Xh Xl)
    (ddExp2NIR_eval E Q pool Xh Xl (Γ := .f64 :: Γ) (.cons w ρ))

theorem ddRoundInNIR_eval (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl w : Binary64) (ρ : Env Γ) :
    (ddRoundInNIR E Q).evalP pool (.cons Xh (.cons Xl (.cons w ρ))) =
      ddRoundInWN E Q Xh Xl w :=
  ddRoundInGIR_eval (ddExp2NIR E Q) pool Xh Xl w ρ (ddExp2N E Q Xh Xl)
    (ddExp2NIR_eval E Q pool Xh Xl (Γ := .f64 :: Γ) (.cons w ρ))

theorem ddRoundNIR_fails (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl w : Binary64) (ρ : Env Γ) :
    (ddRoundNIR E Q).failsP pool (.cons Xh (.cons Xl (.cons w ρ))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

theorem ddRoundInNIR_fails (E : E64Words) (Q : DdWords) (pool : Nat → Binary32) {Γ : List Ty}
    (Xh Xl w : Binary64) (ρ : Env Γ) :
    (ddRoundInNIR E Q).failsP pool (.cons Xh (.cons Xl (.cons w ρ))) = false :=
  Exp.failsP_of_hasFail pool _ rfl _

end Mathri.Exp2
