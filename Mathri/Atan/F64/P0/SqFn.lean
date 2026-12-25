/-
The binary64 `asin_p0` and `acos_p0` on the square-root reduction, with FMA, as Lean models and as
MathriIR programs, and the proof that the programs compute the models. With `a = |x|`:

    a < 1/2:   w = RN(a·a),       zh = a                      (zh, w only selected below)
    a ≥ 1/2:   w = (1 - a)·1/2,   exact,  zh = RN(√w)

and `arcsin z ≈ z + z·w·P(w)` (`Mathri.Atan.F64.P0.SqData`, `z = a` or `√w`). Both functions end in
one tail on `C + K·arcsin z` (`sqTail`), with `(K, C) = (1, 0)` (`asin`, `a < 1/2`), `(-2, π/2)`
(`asin`, above: `arcsin a = π/2 - 2·arcsin √w`), `(-1, π/2)` on `x` (`acos`, `|x| < 1/2`:
`arccos x = π/2 - arcsin x`), `(2, 0)` and `(-2, π)` (`acos`, `x ≥ 1/2` and `x ≤ -1/2`):

    ku = K·u,  s = Ch + ku,  e = (Ch - s) + ku                  Fast2Sum: s + e = Ch + ku
    d = fma(-zh, zh, w),  h = zh·kq,  kq = (K/2)·RN(1/w)         d·h ≈ K·(√w - zh), 0 below 1/2
    c = fma(d, h, Cl) + e,  m = ku·w,  t = fma(m, P(w), c),  s + t

Every operand is computed and the arms are selects (`?:` in C), so the program has no branch
besides the special inputs; it serves the scalar and the SPMD versions. `P` is evaluated by
Estrin's scheme (`sqPoly`). The shells (`asin64IRk`, `acos64IRk`: NaN, `±1`, tiny inputs) are
those of `Mathri.Atan.F64.Fn`.
-/
module

public import Mathri.Atan.F64.FnEval
public import Mathri.Atan.F64.P0.SqData

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Atan.F64.P0.SqData

/-- The words of `1/2`, `2` and `-2`. -/
def wHalf64 : Nat := 0x3fe0000000000000
def wTwo64 : Nat := 0x4000000000000000
def wMTwo64 : Nat := 0xc000000000000000

/-! ## The models -/

/-- `P(w)` by Estrin's scheme. -/
def sqPoly (w : Binary64) : Binary64 :=
  let w2 := w * w
  let w4 := w2 * w2
  let w8 := w4 * w4
  let p1 := ExecFloat.Binary.fma w (d64 wC2) (d64 wC1)
  let p3 := ExecFloat.Binary.fma w (d64 wC4) (d64 wC3)
  let p5 := ExecFloat.Binary.fma w (d64 wC6) (d64 wC5)
  let p7 := ExecFloat.Binary.fma w (d64 wC8) (d64 wC7)
  let p9 := ExecFloat.Binary.fma w (d64 wC10) (d64 wC9)
  let p11 := ExecFloat.Binary.fma w (d64 wC12) (d64 wC11)
  let q0 := ExecFloat.Binary.fma w2 p3 p1
  let q1 := ExecFloat.Binary.fma w2 p7 p5
  let q2 := ExecFloat.Binary.fma w2 p11 p9
  let r0 := ExecFloat.Binary.fma w4 q1 q0
  let r1 := ExecFloat.Binary.fma w4 (d64 wC13) q2
  let p := ExecFloat.Binary.fma w8 r1 r0
  ExecFloat.Binary.fma w p (d64 wC0)

/-- The tail: `s + t` from `w`, `zh`, `ku`, `(Ch, Cl)` and `kq`. -/
def sqTail (w zh ku ch cl kq : Binary64) : Binary64 :=
  let s := ch + ku
  let e := ch - s + ku
  let h := zh * kq
  let d := ExecFloat.Binary.fma (-zh) zh w
  let c1 := ExecFloat.Binary.fma d h cl
  let c2 := c1 + e
  let m := ku * w
  let p := sqPoly w
  let t := ExecFloat.Binary.fma m p c2
  s + t

/-- `arcsin a` for `2^-26 ≤ a < 1`. -/
def sqAsinK (a : Binary64) : Binary64 :=
  let lo := decide ((bits64 a).toNat < (0x3fe0000000000000#64).toNat)
  let wA := a * a
  let wB := (d64 wOne64 - a) * d64 wHalf64
  let w := if lo = true then wA else wB
  let zh := ExecFloat.Binary.sqrt w
  let q := d64 wOne64 / w
  let k2 := zh * d64 wMTwo64
  let nq := -q
  let ku := if lo = true then a else k2
  let ch := if lo = true then d64 wZero64 else d64 wPI2h
  let cl := if lo = true then d64 wZero64 else d64 wPI2l
  let kq := if lo = true then d64 wZero64 else nq
  sqTail w zh ku ch cl kq

/-- `arccos x` for `2^-55 ≤ a = |x| < 1`, from `a` and the word `ux` of `x`. -/
def sqAcosK (a : Binary64) (ux : BitVec 64) : Binary64 :=
  let pos := decide (ux.toNat < (0x8000000000000000#64).toNat)
  let lo := decide ((bits64 a).toNat < (0x3fe0000000000000#64).toNat)
  let wA := a * a
  let wB := (d64 wOne64 - a) * d64 wHalf64
  let w := if lo = true then wA else wB
  let zh := ExecFloat.Binary.sqrt w
  let q := d64 wOne64 / w
  let z2 := zh * d64 wTwo64
  let nz2 := -z2
  let na := -a
  let nq := -q
  let kuA := if pos = true then na else a
  let kuB := if pos = true then z2 else nz2
  let ku := if lo = true then kuA else kuB
  let chB := if pos = true then d64 wZero64 else d64 wPIh
  let ch := if lo = true then d64 wPI2h else chB
  let clB := if pos = true then d64 wZero64 else d64 wPIl
  let cl := if lo = true then d64 wPI2l else clB
  let kqB := if pos = true then q else nq
  let kq := if lo = true then d64 wZero64 else kqB
  sqTail w zh ku ch cl kq

/-- `asin`. -/
def asinSqF (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then x
    else a64Sgn (sqAsinK (d64 (absW x).toNat)) x
  else if (absW x).toNat < wOne64 + 1 then a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `acos`. -/
def acosSqF (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then d64 wPI2h
    else sqAcosK (d64 (absW x).toNat) (bits64 x)
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then d64 wZero64 else d64 wPIh
  else d64 wNaN64

/-! ## The programs -/

/-- `P(w)`, on `[w]`. -/
def sqPolyB : Exp [.f64] .f64 :=
  -- [w2, w]
  .note (.rem "P(w), of degree 13, by Estrin's scheme with w2 = w^2, w4 = w^4, w8 = w^8:") <|
  .note (.rem "arcsin z = z + z*w*P(w), where w = z^2.") <|
  .let_ "w2" (.mul64 (v# 0) (v# 0))
  -- [w4, w2, w]
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  -- [w8, w4, w2, w]
  (.let_ "w8" (.mul64 (v# 0) (v# 0))
  -- [p1, w8, w4, w2, w]
  (.let_ "p1" (.fma64 (v# 3) (.f64 wC2) (.f64 wC1))
  -- [p3, p1, w8, w4, w2, w]
  (.let_ "p3" (.fma64 (v# 4) (.f64 wC4) (.f64 wC3))
  -- [p5, p3, p1, w8, w4, w2, w]
  (.let_ "p5" (.fma64 (v# 5) (.f64 wC6) (.f64 wC5))
  -- [p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "p7" (.fma64 (v# 6) (.f64 wC8) (.f64 wC7))
  -- [p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "p9" (.fma64 (v# 7) (.f64 wC10) (.f64 wC9))
  -- [p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "p11" (.fma64 (v# 8) (.f64 wC12) (.f64 wC11))
  -- [q0, p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "q0" (.fma64 (v# 8) (v# 4) (v# 5))
  -- [q1, q0, p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "q1" (.fma64 (v# 9) (v# 3) (v# 4))
  -- [q2, q1, q0, p11, p9, p7, p5, p3, p1, w8, w4, w2, w]
  (.let_ "q2" (.fma64 (v# 10) (v# 2) (v# 3))
  -- [r0, q2, q1, q0, …, w8 (9), w4 (10), w2, w]
  (.let_ "r0" (.fma64 (v# 10) (v# 1) (v# 2))
  -- [r1, r0, q2, …, w8 (10), w4 (11), w2, w]
  (.let_ "r1" (.fma64 (v# 11) (.f64 wC13) (v# 1))
  -- [p, r1, r0, …, w8 (12), w4, w2, w (15)]
  (.let_ "p" (.fma64 (v# 11) (v# 0) (v# 1))
  (.fma64 (v# 15) (v# 0) (.f64 wC0))))))))))))))))

/-- The tail, on `[kq, cl, ch, ku, zh, w]`. -/
def sqTailB : Exp [.f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  -- [s, kq, cl, ch, ku, zh, w]
  .note (.rem "Tail: C + K*arcsin z, C = ch + cl, ku = K*z rounded. s + e = ch + ku exactly") <|
  .note (.rem "(Fast2Sum).") <|
  .let_ "s" (.add64 (v# 2) (v# 3))
  -- [e, s, kq, cl, ch, ku, zh, w]
  (.let_ "e" (.add64 (.sub64 (v# 3) (v# 0)) (v# 4))
  -- [h, e, s, kq, cl, ch, ku, zh, w]
  (.note (.rem "h = zh*kq, d = w - zh^2 (FMA), so d*h is about K*(sqrt(w) - zh): the error of") <|
   .note (.rem "the rounded square root. It is zero when z = a (kq = 0).") <|
  .let_ "h" (.mul64 (v# 6) (v# 2))
  -- [d, h, e, s, kq, cl, ch, ku, zh, w]
  (.let_ "d" (.fma64 (.neg64 (v# 7)) (v# 7) (v# 8))
  -- [c1, d, h, e, s, kq, cl, ch, ku, zh, w]
  (.let_ "c1" (.fma64 (v# 0) (v# 1) (v# 5))
  -- [c2, c1, d, h, e, s, kq, cl, ch, ku, zh, w]
  (.let_ "c2" (.add64 (v# 0) (v# 3))
  -- [m, c2, c1, d, h, e, s, kq, cl, ch, ku, zh, w]
  (.note (.rem "Result: s + (c2 + m*P(w)), with m = ku*w.") <|
  .let_ "m" (.mul64 (v# 9) (v# 11))
  -- [p, m, c2, c1, d, h, e, s, kq, cl, ch, ku, zh, w]
  (.let_ "p" (.call (ps := [.f64]) (params := ["w"]) "sq_poly" .hot sqPolyB (.tcons (v# 12) .tnil))
  -- [t, p, m, c2, c1, d, h, e, s, …]
  (.let_ "t" (.fma64 (v# 1) (v# 0) (v# 2))
  (.add64 (v# 8) (v# 0))))))))))

section
variable {Γ : List Ty}

/-- The tail as a call. -/
def sqTailIR (w zh ku ch cl kq : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["w", "zh", "ku", "ch", "cl", "kq"])
    "sq_tail" .hot sqTailB
    (.tcons w (.tcons zh (.tcons ku (.tcons ch (.tcons cl (.tcons kq .tnil))))))

/-- `arcsin a`, on `[a, …]`. -/
def sqAsinKIR : Exp (.f64 :: Γ) .f64 :=
  -- [lo, a]
  .note (.rem "arcsin a for 2^-26 <= a < 1. Below 1/2: w = a^2. From 1/2 up: w = (1 - a)/2") <|
  .note (.rem "(exact), since arcsin a = pi/2 - 2*arcsin(sqrt(w)). Both arms are computed and") <|
  .note (.rem "selected, so there is no branch.") <|
  .let_ "lo" (.ult (.bits64 (v# 0)) (.word 0x3fe0000000000000#64))
  -- [wA, lo, a]
  (.let_ "wA" (.mul64 (v# 1) (v# 1))
  -- [wB, wA, lo, a]
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 2)) (.f64 wHalf64))
  -- [w, wB, wA, lo, a]
  (.let_ "w" (.ite (v# 2) (v# 1) (v# 0))
  -- [zh, w, wB, wA, lo, a]
  (.note (.rem "zh = sqrt(w) rounded; q = 1/w for the correction of that rounding.") <|
  .let_ "zh" (.sqrt64 (v# 0))
  -- [q, zh, w, wB, wA, lo, a]
  (.let_ "q" (.div64 (.f64 wOne64) (v# 1))
  -- [k2, q, zh, w, wB, wA, lo, a]
  (.let_ "k2" (.mul64 (v# 1) (.f64 wMTwo64))
  -- [nq, k2, q, zh, w, wB, wA, lo, a]
  (.let_ "nq" (.neg64 (v# 1))
  -- [ku, nq, k2, q, zh, w, wB, wA, lo, a]
  (.note (.rem "K = 1, C = 0 below 1/2; K = -2, C = pi/2 above. ku = K*z, (ch, cl) = C, kq =") <|
   .note (.rem "(K/2)/w.") <|
  .let_ "ku" (.ite (v# 7) (v# 8) (v# 1))
  -- [ch, ku, nq, k2, q, zh, w, wB, wA, lo, a]
  (.let_ "ch" (.ite (v# 8) (.f64 wZero64) (.f64 wPI2h))
  -- [cl, ch, ku, nq, k2, q, zh, w, wB, wA, lo, a]
  (.let_ "cl" (.ite (v# 9) (.f64 wZero64) (.f64 wPI2l))
  -- [kq, cl, ch, ku, nq, k2, q, zh, w, wB, wA, lo, a]
  (.let_ "kq" (.ite (v# 10) (.f64 wZero64) (v# 3))
  (sqTailIR (v# 8) (v# 7) (v# 3) (v# 2) (v# 1) (v# 0)))))))))))))

/-- `arccos x`, on `[a, ux, …]`. -/
def sqAcosKIR : Exp (.f64 :: .u64 :: Γ) .f64 :=
  -- [pos, a, ux]
  .note (.rem "arccos x with a = |x|. pos: x >= 0. Below 1/2: pi/2 -+ arcsin a. From 1/2 up:") <|
  .note (.rem "2*arcsin(sqrt(w)) for x > 0 and pi - 2*arcsin(sqrt(w)) for x < 0, w = (1 -") <|
  .note (.rem "a)/2. All arms are selected, not branched.") <|
  .let_ "pos" (.ult (v# 1) (.word 0x8000000000000000#64))
  -- [lo, pos, a, ux]
  (.let_ "lo" (.ult (.bits64 (v# 1)) (.word 0x3fe0000000000000#64))
  -- [wA, lo, pos, a, ux]
  (.let_ "wA" (.mul64 (v# 2) (v# 2))
  -- [wB, wA, lo, pos, a, ux]
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 3)) (.f64 wHalf64))
  -- [w, wB, wA, lo, pos, a, ux]
  (.let_ "w" (.ite (v# 2) (v# 1) (v# 0))
  -- [zh, w, wB, wA, lo, pos, a, ux]
  (.note (.rem "zh = sqrt(w) rounded; q = 1/w for the correction of that rounding.") <|
  .let_ "zh" (.sqrt64 (v# 0))
  -- [q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "q" (.div64 (.f64 wOne64) (v# 1))
  -- [z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "z2" (.mul64 (v# 1) (.f64 wTwo64))
  -- [nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "nz2" (.neg64 (v# 0))
  -- [na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "na" (.neg64 (v# 9))
  -- [nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "nq" (.neg64 (v# 3))
  -- [kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.note (.rem "\nSelect ku = K*z, C = ch + cl and kq = (K/2)/w by the two conditions.") <|
  .let_ "kuA" (.ite (v# 10) (v# 1) (v# 11))
  -- [kuB, kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "kuB" (.ite (v# 11) (v# 4) (v# 3))
  -- [ku, kuB, kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "ku" (.ite (v# 11) (v# 1) (v# 0))
  -- [chB, ku, kuB, kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "chB" (.ite (v# 13) (.f64 wZero64) (.f64 wPIh))
  -- [ch, chB, ku, kuB, kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "ch" (.ite (v# 13) (.f64 wPI2h) (v# 0))
  -- [clB, ch, chB, ku, kuB, kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "clB" (.ite (v# 15) (.f64 wZero64) (.f64 wPIl))
  -- [cl, clB, ch, chB, ku, kuB, kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "cl" (.ite (v# 15) (.f64 wPI2l) (v# 0))
  -- [kqB, cl, clB, ch, chB, ku, kuB, kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "kqB" (.ite (v# 17) (v# 11) (v# 7))
  -- [kq, kqB, cl, clB, ch, chB, ku, kuB, kuA, nq, na, nz2, z2, q, zh, w, wB, wA, lo, pos, a, ux]
  (.let_ "kq" (.ite (v# 17) (.f64 wZero64) (v# 0))
  (sqTailIR (v# 15) (v# 14) (v# 6) (v# 4) (v# 2) (v# 0)))))))))))))))))))))

end

/-- `asin`. -/
def asinSqIR : Exp [.f64] .f64 := asin64IRk fun _ => sqAsinKIR

/-- `acos`. -/
def acosSqIR : Exp [.f64] .f64 := acos64IRk fun _ => sqAcosKIR

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32) {Γ : List Ty}

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

set_option maxRecDepth 20000 in
private theorem sqPolyB_eval (w : Binary64) : sqPolyB.evalP pool (.cons w .nil) = sqPoly w := by
  simp only [sqPolyB, sqPoly, Exp.evalP, Env.get]

private theorem sqTailB_eval (w zh ku ch cl kq : Binary64) :
    sqTailB.evalP pool (.cons kq (.cons cl (.cons ch (.cons ku (.cons zh (.cons w .nil)))))) =
      sqTail w zh ku ch cl kq := by
  simp only [sqTailB, sqTail, Exp.evalP, Env.get]
  rw [← sqPolyB_eval pool]; rfl

private theorem sqTailIR_eval (w zh ku ch cl kq : Exp Γ .f64) (ρ : Env Γ) :
    (sqTailIR w zh ku ch cl kq).evalP pool ρ = sqTail (w.evalP pool ρ) (zh.evalP pool ρ)
      (ku.evalP pool ρ) (ch.evalP pool ρ) (cl.evalP pool ρ) (kq.evalP pool ρ) :=
  sqTailB_eval pool _ _ _ _ _ _

set_option maxRecDepth 20000 in
private theorem sqAsinKIR_eval (a : Binary64) (ρ : Env Γ) :
    (sqAsinKIR (Γ := Γ)).evalP pool (.cons a ρ) = sqAsinK a := by
  simp only [sqAsinKIR, sqAsinK, Exp.evalP, Env.get, sqTailIR_eval]

set_option maxRecDepth 20000 in
private theorem sqAcosKIR_eval (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (sqAcosKIR (Γ := Γ)).evalP pool (.cons a (.cons ux ρ)) = sqAcosK a ux := by
  simp only [sqAcosKIR, sqAcosK, Exp.evalP, Env.get, sqTailIR_eval]

private theorem asin64IRk_evalSq (x : Binary64) :
    (asin64IRk fun _ => sqAsinKIR).evalP pool (.cons x .nil) = asinSqF x := by
  unfold asin64IRk asinSqF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3]
      change ExecFloat.Binary.ofNatBits (bits64 (sqAsinKIR.evalP pool (.cons _ _)) ^^^ _).toNat = _
      rw [sqAsinKIR_eval]; rfl
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

private theorem acos64IRk_evalSq (x : Binary64) :
    (acos64IRk fun _ => sqAcosKIR).evalP pool (.cons x .nil) = acosSqF x := by
  unfold acos64IRk acosSqF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval, a64let_eval, a64let_eval]
      exact sqAcosKIR_eval _ _ _ _
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

end

theorem asinSqIR_eval (x : Binary64) : asinSqIR.eval (.cons x .nil) = asinSqF x :=
  asin64IRk_evalSq _ x

theorem acosSqIR_eval (x : Binary64) : acosSqIR.eval (.cons x .nil) = acosSqF x :=
  acos64IRk_evalSq _ x

end Mathri.Atan
