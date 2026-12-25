/-
The fast binary64 `exp2_p0` (with and without FMA) as MathriIR programs, and their Lean models.

    if (bits(x) & 0x7fffffffffffffff) < 0x408fa00000000000     -- |x| < 1012, excludes NaN, ±∞
      s  = x + SH                        SH = 1.5·2^44: s = SH + n/256
      r  = x - (s - SH)                  exactly x - n/256, |r| ≤ 2^-9
      sb = bits(s)                       n = 256·k + j
      t  = ofBits(T[2·j] + ((sb >>> 8) <<< 52))       = 2^k·Th[j]
      tr = ofBits(T[2·j + 1])                         = Trel[j], Th[j]·(1 + Trel[j]) ≈ 2^(j/256)
      with FMA:    P = fma(r², fma(r, C4, C3), fma(r, C2, C1)),  q = fma(r, P, tr),  y = fma(t, q, t)
      without FMA: p = r·C1 + r²·((C2 + r·C3) + r²·C4),          q = p + tr,         y = t + t·q
    else
      cold call to the full `exp2_p0` shell (`slow`)
-/
module

public import Mathri.Exp2.F64.P1.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)

/-! ## The Lean models -/

/-- `2^k·Th[j]` from an interleaved 512-entry table `T` and the word `sb` of `s`. -/
def p0TF (T : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  let i := (sb &&& 255#64) <<< 1
  ExecFloat.Binary.ofNatBits
    (T.getD ((i.setWidth 32).toNat % T.length) 0 + ((sb >>> 8) <<< 52)).toNat

/-- `Trel[j]` from an interleaved 512-entry table `T` and the word `sb` of `s`. -/
def p0TrF (T : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  let i := ((sb &&& 255#64) <<< 1) + 1#64
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0).toNat

/-- Estrin FMA polynomial `P ≈ (2^r - 1)/r`. -/
def p0PF (W : E64Words) (r : Binary64) : Binary64 :=
  let r2 := r * r
  ExecFloat.Binary.fma r2 (ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3))
    (ExecFloat.Binary.fma r (d64 W.wC2) (d64 W.wC1))

/-- Fast path of `exp2_p0` with FMA. -/
def p0Fast (W : E64Words) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let s := x + d64 wSH44
  let r := x - (s - d64 wSH44)
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t := p0TF T sb
  let tr := p0TrF T sb
  let q := ExecFloat.Binary.fma r (p0PF W r) tr
  ExecFloat.Binary.fma t q t

/-- Estrin FMA-free polynomial `p ≈ 2^r - 1`. -/
def p0nPF (W : E64Words) (r : Binary64) : Binary64 :=
  let r2 := r * r
  r * d64 W.wC1 + r2 * ((d64 W.wC2 + r * d64 W.wC3) + r2 * d64 W.wC4)

/-- Fast path of `exp2_p0` without FMA. -/
def p0nFast (W : E64Words) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let s := x + d64 wSH44
  let r := x - (s - d64 wSH44)
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t := p0TF T sb
  let tr := p0TrF T sb
  let q := p0nPF W r + tr
  t + t * q

/-- Whole function with a fast path `fast` on `|x| < 1012` and fallback `slow`. -/
def e64p0WrapF (fast slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1.toNat
  then fast x
  else slow x

/-! ## The programs -/

/-- Fast path of `exp2_p0` with FMA on `x` (variable 0). -/
def p0FastIR (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "Fast exp2 for |x| < 1012. SH = 1.5 * 2^44, so s - SH is x rounded to n/256") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH44))
  -- r: [r, s, x]
  (.note (.rem "r = x - n/256, exact, |r| <= 2^-9") <|
    .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
  -- sb: [sb, r, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- idx = (sb & 255) << 1: [idx, sb, r, s, x]
  (.note (.rem "\nThe table holds pairs: n = 256 k + j selects entry j = n mod 256") <|
    .let_ "idx" (.shl (.and (v# 0) (.word 255#64)) 1)
  -- t: [t, idx, sb, r, s, x]
  (.note (.rem "t = 2^k * Th[j], adding k to the exponent field") <|
    .let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 1) 8) 52)))
  -- tr: [tr, t, idx, sb, r, s, x]
  (.note (.rem "tr: the relative correction, Th[j] * (1 + tr) ~ 2^(j/256)") <|
    .let_ "tr" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64)))))
  -- r2: [r2, tr, t, idx, sb, r, s, x]
  (.note (.rem "\nP ~ (2^r - 1) / r by Estrin's scheme") <|
    .let_ "r2" (.mul64 (v# 4) (v# 4))
  -- P: [P, r2, tr, t, idx, sb, r, s, x]
  (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 W.wC4) (.f64 W.wC3))
      (.fma64 (v# 5) (.f64 W.wC2) (.f64 W.wC1)))
  -- q: [q, P, r2, tr, t, idx, sb, r, s, x]
  (.note (.rem "2^x ~ t * (1 + q) with q = r * P + tr") <|
    .let_ "q" (.fma64 (v# 6) (v# 0) (v# 2))
    (.fma64 (v# 4) (v# 0) (v# 4))))))))))

/-- Fast path of `exp2_p0` without FMA on `x` (variable 0). -/
def p0nFastIR (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "Fast exp2 for |x| < 1012. SH = 1.5 * 2^44, so s - SH is x rounded to n/256") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH44))
  -- r: [r, s, x]
  (.note (.rem "r = x - n/256, exact, |r| <= 2^-9") <|
    .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
  -- sb: [sb, r, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- idx = (sb & 255) << 1: [idx, sb, r, s, x]
  (.note (.rem "\nThe table holds pairs: n = 256 k + j selects entry j = n mod 256") <|
    .let_ "idx" (.shl (.and (v# 0) (.word 255#64)) 1)
  -- t: [t, idx, sb, r, s, x]
  (.note (.rem "t = 2^k * Th[j], adding k to the exponent field") <|
    .let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 1) 8) 52)))
  -- tr: [tr, t, idx, sb, r, s, x]
  (.note (.rem "tr: the relative correction, Th[j] * (1 + tr) ~ 2^(j/256)") <|
    .let_ "tr" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64)))))
  -- r2: [r2, tr, t, idx, sb, r, s, x]
  (.note (.rem "\np ~ 2^r - 1 by Estrin's scheme, without FMA") <|
    .let_ "r2" (.mul64 (v# 4) (v# 4))
  -- p: [p, r2, tr, t, idx, sb, r, s, x]
  (.let_ "p" (.add64 (.mul64 (v# 5) (.f64 W.wC1))
      (.mul64 (v# 0) (.add64 (.add64 (.f64 W.wC2) (.mul64 (v# 5) (.f64 W.wC3)))
        (.mul64 (v# 0) (.f64 W.wC4)))))
  -- q: [q, p, r2, tr, t, idx, sb, r, s, x]
  (.note (.rem "2^x ~ t * (1 + q) with q = p + tr") <|
    .let_ "q" (.add64 (v# 0) (v# 2))
    (.add64 (v# 4) (.mul64 (v# 4) (v# 0)))))))))))

/-- Fast `exp2_p0` with FMA, falling back to a cold call to `slow`. -/
def e64p0FastFn (W : E64Words) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) :
    Fn1D :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1))
    (p0FastIR W T)
    (.call (ps := [.f64]) (params := ["x"]) slowName .cold slow.body (.tcons (v# 0) .tnil))⟩

/-- Fast `exp2_p0` without FMA, falling back to a cold call to `slow`. -/
def e64p0nFastFn (W : E64Words) (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) :
    Fn1D :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1))
    (p0nFastIR W T)
    (.call (ps := [.f64]) (params := ["x"]) slowName .cold slow.body (.tcons (v# 0) .tnil))⟩

theorem e64p0FastFn_run (W : E64Words) (T : List (BitVec 64)) (slow : Fn1D)
    (slowName name : String) (x : Binary64) :
    (e64p0FastFn W T slow slowName name).run x = e64p0WrapF (p0Fast W T) slow.run x := by
  unfold e64p0FastFn e64p0WrapF Fn1D.run Exp.eval p0FastIR
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

theorem e64p0nFastFn_run (W : E64Words) (T : List (BitVec 64)) (slow : Fn1D)
    (slowName name : String) (x : Binary64) :
    (e64p0nFastFn W T slow slowName name).run x = e64p0WrapF (p0nFast W T) slow.run x := by
  unfold e64p0nFastFn e64p0WrapF Fn1D.run Exp.eval p0nFastIR
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

end Mathri.Exp2
