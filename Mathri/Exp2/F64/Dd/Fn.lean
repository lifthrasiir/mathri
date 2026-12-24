/-
The models and the programs of the second half of the binary64 double-double mid path (`2^X` of a
double-double and its rounding); `Mathri.Exp2.DdExp` describes them and proves them.
-/
module

public import Mathri.Log2.F64.Dd.Fn
public import Mathri.F64.Word
public import Mathri.F64.EndsW
public import Mathri.Exp2.F64.Kernel
public import Mathri.Exp2.F64.IN.Fn
public import Mathri.F64.Result
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Exp2


open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (DdWords)

/-- The word of `1022`. -/
def wDd1022 : Nat := 0x408ff00000000000

/-- The test of `ddRoundW` and its variants: they decide only for `-1021 < Xh < 1022`. -/
theorem ddRound_range {Xh : Binary64} (f : Fin64 Xh)
    (h : (decide (d64 wM1021 < Xh) && decide (Xh < d64 wDd1022)) = true) :
    -1021 < val Xh ∧ val Xh < 1022 := by
  obtain ⟨fm, vm⟩ := of_decodes (w := wM1021) (q := -1021) (by decide +kernel)
  obtain ⟨fp, vp⟩ := of_decodes (w := wDd1022) (q := 1022) (by decide +kernel)
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have h1 := (lt_iff (a := d64 wM1021) fm f).1 h.1
  have h2 := (lt_iff (b := d64 wDd1022) f fp).1 h.2
  have vm' : val (d64 wM1021) = -1021 := vm.trans (by norm_num)
  have vp' : val (d64 wDd1022) = 1022 := vp.trans (by norm_num)
  constructor <;> linarith only [h1, h2, vm', vp']

/-! ## The Lean model -/

/-- **`2^(Xh + Xl)`** as `(Rh, Rl, sb)`: `Rh + Rl ≈ 2^(Xh + Xl)/2^(sb >> 12)`. -/
noncomputable def ddExp2 (E : E64Words) (Q : DdWords) (Xh Xl : Binary64) :
    Binary64 × Binary64 × BitVec 64 :=
  let s := Xh + d64 wSH64
  let kd := s - d64 wSH64
  let sb := word64 s
  let rh0 := Xh - kd
  let rh := rh0 + Xl
  let bb := rh - rh0
  let rl := (rh0 - (rh - bb)) + (Xl - bb)
  let t := ExecFloat.Binary.fma (ExecFloat.Binary.fma (ExecFloat.Binary.fma (d64 Q.e6) rh
    (d64 Q.e5)) rh (d64 Q.e4)) rh (d64 Q.e3)
  let s2 := ddStep (d64 Q.e2h) (d64 Q.e2l) rh t (d64 0)
  let s1 := ddStep (d64 Q.e1h) (d64 Q.e1l) rh s2.1 s2.2
  let ph := rh * s1.1
  let pl := ExecFloat.Binary.fma rh s1.1 (-ph)
  let pl2 := ExecFloat.Binary.fma rh s1.2 pl
  let oh := d64 wOne64 + ph
  let oe := (d64 wOne64 - oh) + ph
  let ol := oe + pl2
  let cl0 := rl * d64 Q.e1h
  let ol2 := ExecFloat.Binary.fma oh (ExecFloat.Binary.fma (cl0 * d64 0x3fe0000000000000) cl0 cl0)
    ol
  let t0h := tabF E.T0h (sb >>> 6)
  let t0l := tabF E.T0l (sb >>> 6)
  let t1h := tabF E.T1h sb
  let t1l := tabF E.T1l sb
  let th := t0h * t1h
  let tl := ExecFloat.Binary.fma t0h t1h (-th) + (t0h * t1l + t0l * t1h)
  let Rh := th * oh
  (Rh, ExecFloat.Binary.fma th oh (-Rh) + (th * ol2 + tl * oh), sb)

/-- **The mid path's word for `cr`**: `RN(2^X)`, or `wUnd`. -/
noncomputable def ddRoundW (E : E64Words) (Q : DdWords) (Xh Xl w : Binary64) : BitVec 64 :=
  if decide (d64 wM1021 < Xh) && decide (Xh < d64 wDd1022) then
    let k := ddExp2 E Q Xh Xl
    let eps := k.1 * w
    let lb := k.1 + (k.2.1 - eps)
    let ub := k.1 + (k.2.1 + eps)
    if decide (word64 ub = word64 lb) then word64 lb + ((k.2.2 >>> 12) <<< 52) else wUnd
  else wUnd

/-- **The mid path's word for `_in`**: the lower end `L` of `[L, L⁺] ∋ 2^X`, or `wUnd`. -/
noncomputable def ddRoundInW (E : E64Words) (Q : DdWords) (Xh Xl w : Binary64) : BitVec 64 :=
  if decide (d64 wM1021 < Xh) && decide (Xh < d64 wDd1022) then
    let k := ddExp2 E Q Xh Xl
    let eps := k.1 * w
    let y := k.1 + k.2.1
    let d := (k.1 - y) + k.2.1
    if decide (eps < absF d) then word64 y + ((k.2.2 >>> 12) <<< 52) - (word64 d >>> 63)
    else wUnd
  else wUnd

/-! ## The programs -/

/-- **`ddExp2`** on `[Xh, Xl]`: the tuple `(Rh, Rl, sb)`. -/
def ddExp2IR (E : E64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  -- s: [Xh, Xl]
  .let_ (.add64 (v# 0) (.f64 wSH64))
  -- kd: [s, Xh, Xl]
  (.let_ (.sub64 (v# 0) (.f64 wSH64))
  -- sb: [kd, s, Xh, Xl]
  (.let_ (.bits64 (v# 1))
  -- rh0: [sb, kd, s, Xh, Xl]
  (.let_ (.sub64 (v# 3) (v# 1))
  -- rh: [rh0, sb, kd, s, Xh, Xl]
  (.let_ (.add64 (v# 0) (v# 5))
  -- bb: [rh, rh0, sb, kd, s, Xh, Xl]
  (.let_ (.sub64 (v# 0) (v# 1))
  -- rl: [bb, rh, rh0, sb, kd, s, Xh, Xl]
  (.let_ (.add64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 7) (v# 0)))
  -- t: [rl, bb, rh, rh0, sb, …]
  (.let_ (.fma64 (.fma64 (.fma64 (.f64 Q.e6) (v# 2) (.f64 Q.e5)) (v# 2) (.f64 Q.e4)) (v# 2)
      (.f64 Q.e3))
  -- l0: [t, rl, bb, rh, …]
  (.let_ (.f64 0)
  -- [l0, t, rl, bb, rh, …]: `rh` at 2, then 4, below the pair
  (.unpack (ddStepIR Q.e2h Q.e2l (.succ (.succ .zero)))
  (.unpack (ddStepIR Q.e1h Q.e1l (.succ (.succ (.succ (.succ .zero)))))
  -- ph: [l1, h1, l2, h2, l0, t, rl(6), bb, rh(8), rh0, sb(10), kd, s, Xh, Xl]
  (.let_ (.mul64 (v# 8) (v# 1))
  -- pl: [ph, l1, h1, …, rh(9)]
  (.let_ (.fma64 (v# 9) (v# 2) (.neg64 (v# 0)))
  -- pl2: [pl, ph, l1, h1, …, rh(10)]
  (.let_ (.fma64 (v# 10) (v# 2) (v# 0))
  -- oh: [pl2, pl, ph, …]
  (.let_ (.add64 (.f64 wOne64) (v# 2))
  -- oe: [oh, pl2, pl, ph, …]
  (.let_ (.add64 (.sub64 (.f64 wOne64) (v# 0)) (v# 3))
  -- ol: [oe, oh, pl2, …]
  (.let_ (.add64 (v# 0) (v# 2))
  -- cl0: [ol, oe, oh, pl2, pl, ph, l1, h1, l2, h2, l0, t, rl(12), …]
  (.let_ (.mul64 (v# 12) (.f64 Q.e1h))
  -- ol2: [cl0, ol, oe, oh, …]
  (.let_ (.fma64 (v# 3) (.fma64 (.mul64 (v# 0) (.f64 0x3fe0000000000000)) (v# 0) (v# 0)) (v# 1))
  -- t0h: [ol2, cl0, ol, oe, oh, pl2, pl, ph, l1, h1, l2, h2, l0, t, rl, bb, rh, rh0, sb(18)]
  (.let_ (tabIR E.T0h (.shr (v# 18) 6))
  (.let_ (tabIR E.T0l (.shr (v# 19) 6))
  (.let_ (tabIR E.T1h (v# 20))
  (.let_ (tabIR E.T1l (v# 21))
  -- th: [t1l, t1h, t0l, t0h, ol2, cl0, ol, oe, oh, …]
  (.let_ (.mul64 (v# 3) (v# 1))
  -- tl: [th, t1l, t1h, t0l, t0h, …]
  (.let_ (.add64 (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2))))
  -- Rh: [tl, th, t1l, t1h, t0l, t0h, ol2, cl0, ol, oe, oh(10), …]
  (.let_ (.mul64 (v# 1) (v# 10))
  -- [Rh, tl, th, t1l, t1h, t0l, t0h, ol2(7), cl0, ol, oe, oh(11), …, sb(25)]
  (.tcons (v# 0)
    (.tcons (.add64 (.fma64 (v# 2) (v# 11) (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 2) (v# 7)) (.mul64 (v# 1) (v# 11))))
    (.tcons (v# 25) .tnil))))))))))))))))))))))))))))

/-- **`ddRoundW`** on `[Xh, Xl, w]`. -/
def ddRoundIR (E : E64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) .u64 :=
  .ite (.lt64 (.f64 wM1021) (v# 0))
    (.ite (.lt64 (v# 0) (.f64 wDd1022))
      (.unpack (ddExp2IR E Q)
      -- eps: [sb, Rl, Rh, Xh, Xl, w]
      (.let_ (.mul64 (v# 2) (v# 5))
      -- lb: [eps, sb, Rl, Rh]
      (.let_ (.add64 (v# 3) (.sub64 (v# 2) (v# 0)))
      -- ub: [lb, eps, sb, Rl, Rh]
      (.let_ (.add64 (v# 4) (.add64 (v# 3) (v# 1)))
      -- [ub, lb, eps, sb]
      (.ite (.eq (.bits64 (v# 0)) (.bits64 (v# 1)))
        (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 3) 12) 52))
        (.word wUnd))))))
      (.word wUnd))
    (.word wUnd)

/-- **`ddRoundInW`** on `[Xh, Xl, w]`. -/
def ddRoundInIR (E : E64Words) (Q : DdWords) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: Γ) .u64 :=
  .ite (.lt64 (.f64 wM1021) (v# 0))
    (.ite (.lt64 (v# 0) (.f64 wDd1022))
      (.unpack (ddExp2IR E Q)
      -- eps: [sb, Rl, Rh, Xh, Xl, w]
      (.let_ (.mul64 (v# 2) (v# 5))
      -- y: [eps, sb, Rl, Rh]
      (.let_ (.add64 (v# 3) (v# 2))
      -- d: [y, eps, sb, Rl, Rh]
      (.let_ (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))
      -- [d, y, eps, sb]
      (.ite (.lt64 (v# 2) (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.isub (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 3) 12) 52)) (.shr (.bits64 (v# 0)) 63))
        (.word wUnd))))))
      (.word wUnd))
    (.word wUnd)

end Mathri.Exp2
