/-
The binary64 `expm1` as MathriIR programs, and their Lean models, around any kernel of the binary64
`exp` (`Mathri.Exp2.Ker64`, `(th, fl, sb)` with `th + fl ≈ 2^(x/log 2 - ie)` and `ie` in the word
`sb`) and, for `cr`, any two accurate paths (words → binary64, `Mathri.Exp2.AccIR`).

    ux = bits(x), ax = ux without its sign
    ax < 2^-54                       → x                       (±0 and subnormals included)
    ax < 1/16                        → the polynomial path
    1/16 ≤ x < 0x1.62e42fefa39fp9    → the exp path            (the least binary64 above 1024·log 2)
    x ≥ 0x1.62e42fefa39fp9, +∞       → +∞
    -0x1.2b708872320e2p5 < x ≤ -1/16 → the exp path
    x ≤ -0x1.2b708872320e2p5         → -1 + 2^-60 = -1         (e^x < 2^-54 there; inexact)
    -∞                               → -1
    NaN                              → NaN

The polynomial path keeps `e^x - 1 = x + x²/2 + x³/2·Q(x)`, `Q(x) = Σ 2x^k/(k + 3)!`, as a pair
`(s, l)`:

    hx = x·0.5;  x2h = x·hx;  x2l = x·hx - x2h        exact (an FMA, or Dekker's product)
    s = x + x2h;  e = x2h - (s - x)                    Fast2Sum, exact
    n = (x·x2h)·q,  q ≈ Q(x)                           Horner, C₀ … C₉
    l = e + (x2l + n)
    w = |x|·(x2h·2^-51 + 2^-104)                       the width of Ziv's test

The exp path keeps `e^x - 1 = 2^ie·(T - 2^-ie)`, `T = 2^(x/log 2 - ie) ≈ th + fl`, as a pair
`(s, l)` in the scale of `T`, with `m = 2^-ie` from the word of `sb`:

    x > 0:  A = th,  B = m (0 from 709 up),  F = fl    s + l ≈ T - 2^-ie
    x < 0:  A = m,   B = th,  F = -fl                  s + l ≈ 2^-ie - T
    s = A - B;  e = (A - s) - B;  l = e + F;  w = A·2^-62

and the result, `s + l` rounded (`p0`) or Ziv's test's `lb` (`cr`), is scaled by `2^ie` through the
word and takes the sign of `x`.
-/
module

public import Mathri.Exp2.F64.Fn
public import Mathri.Expm1.Spec
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64)

/-! ## The words -/

/-- `0.5`. -/
def wHalfE : Nat := 0x3fe0000000000000
/-- `2^-51`, the width of the polynomial path relative to `|x|·x2h`. -/
def wKp : Nat := 0x3cc0000000000000
/-- `2^-104`, the floor of that width relative to `|x|`. -/
def wCw : Nat := 0x3970000000000000
/-- `2^-62`, the width of the exp path relative to `A`. -/
def wK62 : Nat := 0x3c10000000000000
/-- Below it, `|x| < 2^-54`: `x`. -/
def wTinyE : BitVec 64 := 0x3c90000000000000#64
/-- Below it, `|x| < 1/16`: the polynomial. -/
def wPolyE : BitVec 64 := 0x3fb0000000000000#64
/-- The least binary64 above `1024·log 2`. -/
def wHiE : BitVec 64 := 0x40862e42fefa39f0#64
/-- From it up (negative words), `x ≤ -0x1.2b708872320e2p5`: `-1`. -/
def wLoE : BitVec 64 := 0xc042b708872320e2#64
/-- Magnitude of `wLoE`: below it, `|x| < 0x1.2b708872320e2p5`. -/
def wLoAbsE : BitVec 64 := 0x4042b708872320e2#64
/-- `709`: from it up, `m = 2^-ie` is replaced by `0`. -/
def w709 : BitVec 64 := 0x4086280000000000#64

/-- The coefficients `Cₖ ≈ 2/(k + 3)!`, `k = 0 … 9`. -/
def emCs : List Nat :=
  [0x3fd5555555555555, 0x3fb5555555555555, 0x3f91111111111111, 0x3f66c16c16c16c17,
   0x3f3a01a01a01a01a, 0x3f0a01a01a01a01a, 0x3ed71de3a556c734, 0x3ea27e4fb7789f5c,
   0x3e6ae64567f544e4, 0x3e31eed8eff8d898]

/-! ## Horner's scheme -/

/-- Horner's scheme with FMA: `c₀ + x·(c₁ + x·(…))`. -/
def emHor (x : Binary64) : List Nat → Binary64
  | [] => d64 0
  | [c] => d64 c
  | c :: c' :: cs => ExecFloat.Binary.fma x (emHor x (c' :: cs)) (d64 c)

/-- Horner's scheme without FMA. -/
def emHorN (x : Binary64) : List Nat → Binary64
  | [] => d64 0
  | [c] => d64 c
  | c :: c' :: cs => d64 c + x * emHorN x (c' :: cs)

/-- `emHor` on `x` on top of the context. -/
def emHorIR {Γ : List Ty} : List Nat → Exp (.f64 :: Γ) .f64
  | [] => .f64 0
  | [c] => .f64 c
  | c :: c' :: cs => .fma64 (v# 0) (emHorIR (c' :: cs)) (.f64 c)

/-- `emHorN` on `x` on top of the context. -/
def emHorNIR {Γ : List Ty} : List Nat → Exp (.f64 :: Γ) .f64
  | [] => .f64 0
  | [c] => .f64 c
  | c :: c' :: cs => .add64 (.f64 c) (.mul64 (v# 0) (emHorNIR (c' :: cs)))

theorem emHorIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    ∀ cs : List Nat, (emHorIR cs).evalP pool (.cons x ρ) = emHor x cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
      simp only [emHorIR, emHor, Exp.evalP, Env.get, emHorIR_eval pool x ρ (c' :: cs)]

theorem emHorNIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    ∀ cs : List Nat, (emHorNIR cs).evalP pool (.cons x ρ) = emHorN x cs
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
      simp only [emHorNIR, emHorN, Exp.evalP, Env.get, emHorNIR_eval pool x ρ (c' :: cs)]

/-! ## Estrin's scheme for `emCs` (degree 9, `c0 + x · P1(x)`) -/

/-- Estrin evaluation of `emCs` with FMA: `c0 + x · P1(x)` where `P1` is degree-8 Estrin. -/
def emEst (x : Binary64) : Binary64 :=
  let x2 := x * x
  let x4 := x2 * x2
  let p12 := ExecFloat.Binary.fma x (d64 0x3f91111111111111) (d64 0x3fb5555555555555)
  let p34 := ExecFloat.Binary.fma x (d64 0x3f3a01a01a01a01a) (d64 0x3f66c16c16c16c17)
  let p56 := ExecFloat.Binary.fma x (d64 0x3ed71de3a556c734) (d64 0x3f0a01a01a01a01a)
  let p78 := ExecFloat.Binary.fma x (d64 0x3e6ae64567f544e4) (d64 0x3ea27e4fb7789f5c)
  let q0 := ExecFloat.Binary.fma x2 p34 p12
  let q1 := ExecFloat.Binary.fma x2 (ExecFloat.Binary.fma x2 (d64 0x3e31eed8eff8d898) p78) p56
  let p1 := ExecFloat.Binary.fma x4 q1 q0
  ExecFloat.Binary.fma x p1 (d64 0x3fd5555555555555)

/-- Estrin evaluation of `emCs` without FMA. -/
def emEstN (x : Binary64) : Binary64 :=
  let x2 := x * x
  let x4 := x2 * x2
  let p12 := d64 0x3fb5555555555555 + x * d64 0x3f91111111111111
  let p34 := d64 0x3f66c16c16c16c17 + x * d64 0x3f3a01a01a01a01a
  let p56 := d64 0x3f0a01a01a01a01a + x * d64 0x3ed71de3a556c734
  let p78 := d64 0x3ea27e4fb7789f5c + x * d64 0x3e6ae64567f544e4
  let q0 := p12 + x2 * p34
  let q1 := p56 + x2 * (p78 + x2 * d64 0x3e31eed8eff8d898)
  let p1 := q0 + x4 * q1
  d64 0x3fd5555555555555 + x * p1

/-- `emEst` on `x` on top of the context. -/
def emEstIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- x2: [x2, x]
  .note (.rem "Q(x) = sum 2 x^k/(k+3)!, k = 0..9, by Estrin's scheme.") <|
  .let_ "x2" (.mul64 (v# 0) (v# 0))
  -- x4: [x4, x2, x]
  (.let_ "x4" (.mul64 (v# 0) (v# 0))
  -- p12: [p12, x4, x2, x]
  (.let_ "p12" (.fma64 (v# 2) (.f64 0x3f91111111111111) (.f64 0x3fb5555555555555))
  -- p34: [p34, p12, x4, x2, x]
  (.let_ "p34" (.fma64 (v# 3) (.f64 0x3f3a01a01a01a01a) (.f64 0x3f66c16c16c16c17))
  -- p56: [p56, p34, p12, x4, x2, x]
  (.let_ "p56" (.fma64 (v# 4) (.f64 0x3ed71de3a556c734) (.f64 0x3f0a01a01a01a01a))
  -- p78: [p78, p56, p34, p12, x4, x2, x]
  (.let_ "p78" (.fma64 (v# 5) (.f64 0x3e6ae64567f544e4) (.f64 0x3ea27e4fb7789f5c))
  -- q0: [q0, p78, p56, p34, p12, x4, x2, x]
  (.let_ "q0" (.fma64 (v# 5) (v# 2) (v# 3))
  -- q1: [q1, q0, p78, p56, p34, p12, x4, x2, x]
  (.let_ "q1" (.fma64 (v# 6) (.fma64 (v# 6) (.f64 0x3e31eed8eff8d898) (v# 1)) (v# 2))
  -- p1: [p1, q1, q0, p78, p56, p34, p12, x4, x2, x]
  (.let_ "p1" (.fma64 (v# 6) (v# 0) (v# 1))
    (.fma64 (v# 9) (v# 0) (.f64 0x3fd5555555555555))))))))))

/-- `emEstN` on `x` on top of the context. -/
def emEstNIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Q(x) = sum 2 x^k/(k+3)!, k = 0..9, by Estrin's scheme.") <|
  .let_ "x2" (.mul64 (v# 0) (v# 0))
  (.let_ "x4" (.mul64 (v# 0) (v# 0))
  (.let_ "p12" (.add64 (.f64 0x3fb5555555555555) (.mul64 (v# 2) (.f64 0x3f91111111111111)))
  (.let_ "p34" (.add64 (.f64 0x3f66c16c16c16c17) (.mul64 (v# 3) (.f64 0x3f3a01a01a01a01a)))
  (.let_ "p56" (.add64 (.f64 0x3f0a01a01a01a01a) (.mul64 (v# 4) (.f64 0x3ed71de3a556c734)))
  (.let_ "p78" (.add64 (.f64 0x3ea27e4fb7789f5c) (.mul64 (v# 5) (.f64 0x3e6ae64567f544e4)))
  (.let_ "q0" (.add64 (v# 3) (.mul64 (v# 5) (v# 2)))
  (.let_ "q1" (.add64 (v# 2) (.mul64 (v# 6) (.add64 (v# 1) (.mul64 (v# 6) (.f64 0x3e31eed8eff8d898)))))
  (.let_ "p1" (.add64 (v# 1) (.mul64 (v# 6) (v# 0)))
    (.add64 (.f64 0x3fd5555555555555) (.mul64 (v# 9) (v# 0)))))))))))

theorem emEstIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (emEstIR (Γ := Γ)).evalP pool (.cons x ρ) = emEst x := rfl

theorem emEstNIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (emEstNIR (Γ := Γ)).evalP pool (.cons x ρ) = emEstN x := rfl

/-! ## The polynomial path -/

/-- `|x|` through the word. -/
def emAbs (x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) &&& 0x7fffffffffffffff#64).toNat

/-- The pair of the polynomial path and its width, `(s, l, w)`, for any Horner scheme `hor` and any
`lo x hx x2h = x·hx - x2h`. -/
def emPolyP (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let hx := x * d64 wHalfE
  let x2h := x * hx
  let x2l := lo x hx x2h
  let s := x + x2h
  let e := x2h - (s - x)
  let n := x * x2h * hor x
  (s, e + (x2l + n), emAbs x * (x2h * d64 wKp + d64 wCw))

/-- `x·hx - x2h` by an FMA. -/
def fmaLo (x hx x2h : Binary64) : Binary64 := ExecFloat.Binary.fma x hx (-x2h)

/-! ## The exp path -/

/-- The pair of the exp path and its width, and the word `K = ie·2^52`: `(s, l, w, K)`. -/
def emExpP (ker : Ker64) (x : Binary64) : Binary64 × Binary64 × Binary64 × BitVec 64 :=
  let r := ker x
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let K := (r.2.2 >>> 12) <<< 52
  let m : Binary64 := ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 - K).toNat
  let neg := (0x7fffffffffffffff#64).toNat < ux.toNat
  let A := if neg then m else r.1
  let B := if neg then r.1 else if ux.toNat < w709.toNat then m else d64 0
  let F := if neg then -r.2.1 else r.2.1
  let s := A - B
  (s, A - s - B + F, A * d64 wK62, K)

/-- The end of the exp path: `y·2^ie` through the word, with the sign of `x`. -/
def emFin (x : Binary64) (K : BitVec 64) (y : Binary64) : Binary64 :=
  let r : Binary64 := ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + K).toNat
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0x8000000000000000#64).toNat then r
  else -r

/-! ## The shell -/

/-- `-1 + 2^-60`, which rounds to `-1` and raises inexact: the result below `-0x1.2b708872320e2p+5`. -/
def mlo64 : Binary64 := d64 0xbff0000000000000 + d64 0x3c30000000000000

/-- The whole function around the paths. -/
def em64G (poly ex : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wPolyE.toNat then
    if ax.toNat < wTinyE.toNat then x else poly x
  else if 0 < ((if ax.toNat < wLoAbsE.toNat then 1#64 else 0#64) |||
      (if ux.toNat < wHiE.toNat then 1#64 else 0#64)).toNat then
    ex x
  else if ux.toNat < (0x8000000000000000#64).toNat then
    if ux.toNat < (0x7ff0000000000001#64).toNat then ExecFloat.Binary.ofNatBits 0x7ff0000000000000
    else ExecFloat.Binary.ofNatBits 0x7ff8000000000000
  else if ux.toNat < (0xfff0000000000000#64).toNat then mlo64
  else if ux.toNat < (0xfff0000000000001#64).toNat then mone64
  else ExecFloat.Binary.ofNatBits 0x7ff8000000000000

/-- Ziv's test on `(h, l)` with the width `w`: `fin lb` when `lb = ub`, else the accurate path on the
word `u`. -/
def emZiv (fin : Binary64 → Binary64) (acc : BitVec 64 → Binary64) (u : BitVec 64)
    (h l w : Binary64) : Binary64 :=
  let lb := h + (l - w)
  let ub := h + (l + w)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then acc u else fin lb

/-- The word of `x`. -/
abbrev wordOf (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- `p0`'s polynomial path. -/
def emPolyF (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (x : Binary64) : Binary64 :=
  let p := emPolyP hor lo x
  p.1 + p.2.1

/-- `p0`'s exp path. -/
def emExpF (ker : Ker64) (x : Binary64) : Binary64 :=
  let p := emExpP ker x
  emFin x p.2.2.2 (p.1 + p.2.1)

/-- `cr`'s polynomial path. -/
def emPolyCRF (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64)
    (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := emPolyP hor lo x
  emZiv id acc (wordOf x) p.1 p.2.1 p.2.2

/-- `cr`'s exp path, with the accurate paths `accP` for `x > 0` and `accN` for `x < 0`. -/
def emExpCRF (ker : Ker64) (accP accN : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  let p := emExpP ker x
  emZiv (emFin x p.2.2.2)
    (fun u => if u.toNat < (0x8000000000000000#64).toNat then accP u else accN u)
    (wordOf x) p.1 p.2.1 p.2.2.1

/-- `p0`. -/
def em64F (ker : Ker64) (hor : Binary64 → Binary64) (lo : Binary64 → Binary64 → Binary64 → Binary64) :
    Binary64 → Binary64 :=
  em64G (emPolyF hor lo) (emExpF ker)

/-- `cr`, with the accurate paths `accS` (polynomial range, both signs), `accP` and `accN`. -/
def em64CRF (ker : Ker64) (hor : Binary64 → Binary64)
    (lo : Binary64 → Binary64 → Binary64 → Binary64) (accS accP accN : BitVec 64 → Binary64) :
    Binary64 → Binary64 :=
  em64G (emPolyCRF hor lo accS) (emExpCRF ker accP accN)

/-! ## The programs -/

/-- The context of the paths: `x`, then `ax`, `ux` and `x`. -/
abbrev EmCtx : List Ty := [.f64, .u64, .u64, .f64]

/-- A test `a` placed before a chain of tests that, when `a` holds, reaches the same arm `E`. -/
theorem ite_skip {α : Type} {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    {E O R : α} (h : a → b ∨ (¬ c ∧ d)) :
    (if a then E else if b then E else if c then O else if d then E else R) =
      (if b then E else if c then O else if d then E else R) := by
  by_cases ha : a
  · rcases h ha with hb | ⟨hc, hd⟩ <;> simp [*]
  · simp [ha]

/-- The whole program around the paths, as `em64G`. -/
def em64IRG (poly ex : {Γ : List Ty} → Exp (.f64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "expm1: split on the magnitude ax and the word ux of x.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.ite (.ult (v# 0) (.word wPolyE))
    (.note (.rem "|x| < 1/16: below 2^-54 the result is x itself, else the polynomial path.") <|
     .ite (.ult (v# 0) (.word wTinyE))
      (.flag .underflow (v# 2) (v# 2))
      (.let_ "x" (v# 2) poly))
    -- `|x|` below `0x1.2b708872320e2p5` first, so that the branch does not depend on the sign
    (.note (.rem "Exp path: 1/16 <= |x| < 0x1.2b708872320e2p5, or x below 1024*log(2).") <|
     .ite (.ult (v# 0) (.word wLoAbsE)) (.let_ "x" (v# 2) ex)
    (.ite (.ult (v# 1) (.word wHiE)) (.let_ "x" (v# 2) ex)
      (.note (.rem "x >= 1024*log(2), +inf or NaN; else x <= -0x1.2b708872320e2p5 or NaN.") <|
       .ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.ite (.ult (v# 1) (.word 0x7ff0000000000001#64))
          -- x·2^1000 overflows for a finite x ≥ 709
          (.flag .overflow (.mul64 (v# 2) (.f64 0x7e70000000000000))
            (.ofBits64 (.word 0x7ff0000000000000#64)))
          (.ofBits64 (.word 0x7ff8000000000000#64)))
        -- -1 + 2^-60 is inexact on a finite x, and rounds to -1
        (.ite (.ult (v# 1) (.word 0xfff0000000000000#64))
          (.add64 (.f64 0xbff0000000000000) (.opq64 (.f64 0x3c30000000000000)))
          (.ite (.ult (v# 1) (.word 0xfff0000000000001#64))
            (.ofBits64 (.word 0xbff0000000000000#64))
            (.ofBits64 (.word 0x7ff8000000000000#64)))))))))

theorem em64IRG_eval {poly ex : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {polyF exF : Binary64 → Binary64}
    (hp : ∀ {Γ : List Ty} (a : Binary64) (ρ : Env Γ),
      (poly (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = polyF a)
    (he : ∀ {Γ : List Ty} (a : Binary64) (ρ : Env Γ),
      (ex (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = exF a) (x : Binary64) :
    (em64IRG poly ex).eval (.cons x .nil) = em64G polyF exF x := by
  unfold em64IRG em64G Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hp, he]
  split_ifs <;> first | rfl | simp_all

/-- The pair of the polynomial path on `x` on top of the context, for a Horner program `horIR` and a
program `loIR` of `x·hx - x2h` on `[x2h, hx, x, …]`: the tuple `(s, l, w)`. -/
def emPolyIR (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  -- hx: [hx, x]
  .note (.rem "Polynomial path: e^x - 1 = x + x^2/2 + x^3/2*Q(x) as a pair (s, l), and the") <|
  .note (.rem "width w of the rounding test. x2h + x2l = x*x/2 exactly.") <|
  .let_ "hx" (.mul64 (v# 0) (.f64 wHalfE))
  -- x2h: [x2h, hx, x]
  (.let_ "x2h" (.mul64 (v# 1) (v# 0))
  -- x2l: [x2l, x2h, hx, x]
  (.let_ "x2l" loIR
  -- s: [s, x2l, x2h, hx, x]
  (.note (.rem "Fast2Sum: s + e = x + x2h exactly.") <|
   .let_ "s" (.add64 (v# 3) (v# 1))
  -- e: [e, s, x2l, x2h, hx, x]
  (.let_ "e" (.sub64 (v# 2) (.sub64 (v# 0) (v# 4)))
  -- q: [q, e, s, x2l, x2h, hx, x]
  (.note (.rem "n = x^3/2 * Q(x), the rest of the series.") <|
   .let_ "q" (.let_ "x" (v# 5) horIR)
  -- n: [n, q, e, s, x2l, x2h, hx, x]
  (.let_ "n" (.mul64 (.mul64 (v# 6) (v# 4)) (v# 0))
  (.note (.rem "l = e + x2l + n. Width w = |x|*(x2h*2^-51 + 2^-104).") <|
   .tcons (v# 3)
    (.tcons (.add64 (v# 2) (.add64 (v# 4) (v# 0)))
      (.tcons (.mul64 (.ofBits64 (.and (.bits64 (v# 7)) (.word 0x7fffffffffffffff#64)))
          (.add64 (.mul64 (v# 5) (.f64 wKp)) (.f64 wCw))) .tnil)))))))))

theorem emPolyIR_eval {horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {hor : Binary64 → Binary64}
    (hh : ∀ {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
      (horIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = hor x)
    {loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64}
    {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hl : ∀ {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ),
      (loIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
        lo x hx x2h)
    {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (emPolyIR horIR loIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      ((emPolyP hor lo x).1, (emPolyP hor lo x).2.1, (emPolyP hor lo x).2.2, ()) := by
  simp only [emPolyIR, emPolyP, emAbs, Exp.evalP, Env.get, hh, hl]

/-- `fmaLo` on `[x2h, hx, x, …]`. -/
def fmaLoIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .fma64 (v# 2) (v# 1) (.neg64 (v# 0))

theorem fmaLoIR_eval {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ) :
    (fmaLoIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
      fmaLo x hx x2h := rfl

/-- The pair of the exp path on `x` on top of the context, around a kernel program: the tuple
`(s, l, w, K)`. All selects have variable arms so the emitter prints `?:` (`fcsel`). -/
def emExpIR (kerIR : Ker64IR) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64, .u64]) :=
  -- [sb, fl, th, x]
  .note (.rem "Exp path. The kernel gives th + fl = 2^(x/log 2 - ie), and ie in sb.") <|
  .unpack kerIR
  -- K: [K, sb, fl, th, x]
  (.note (.rem "K = ie*2^52, the exponent to add to the result; m = 2^-ie.") <|
   .let_ "K" (.shl (.shr (v# 0) 12) 52)
  -- m: [m, K, sb, fl, th, x]
  (.let_ "m" (.ofBits64 (.isub (.word 0x3ff0000000000000#64) (v# 0)))
  -- ux: [ux, m, K, sb, fl, th, x]
  (.let_ "ux" (.bits64 (v# 5))
  -- z0: [z0, ux, m, K, sb, fl, th, x]
  (.note (.rem "e^x - 1 = 2^ie*(T - 2^-ie), T = th + fl. From x >= 709 on, 2^-ie is dropped") <|
   .note (.rem "(replaced by 0).") <|
   .let_ "z0" (.f64 0)
  -- m709: [m709, z0, ux, m, K, sb, fl, th, x]
  (.let_ "m709" (.ite (.ult (v# 1) (.word w709)) (v# 2) (v# 0))
  -- nfl: [nfl, m709, z0, ux, m, K, sb, fl, th, x]
  (.let_ "nfl" (.neg64 (v# 6))
  -- A: [A, nfl, m709, z0, ux, m, K, sb, fl, th, x]
  (.note (.rem "Order the operands: x > 0: A = th, B = 2^-ie, F = fl (s + l = T - 2^-ie);") <|
   .note (.rem "x < 0: A = 2^-ie, B = th, F = -fl (s + l = 2^-ie - T).") <|
   .let_ "A" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 3)) (v# 4) (v# 8))
  -- B: [B, A, nfl, m709, z0, ux, m, K, sb, fl, th, x]
  (.let_ "B" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 4)) (v# 9) (v# 2))
  -- F: [F, B, A, nfl, m709, z0, ux, m, K, sb, fl, th, x]
  (.let_ "F" (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 5)) (v# 2) (v# 9))
  -- s: [s, F, B, A, nfl, m709, z0, ux, m, K, sb, fl, th, x]
  (.note (.rem "Fast2Sum: s = A - B, l = its error + F. Test width w = A*2^-62.") <|
   .let_ "s" (.sub64 (v# 2) (v# 1))
  (.tcons (v# 0)
    (.tcons (.add64 (.sub64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
      (.tcons (.mul64 (v# 3) (.f64 wK62))
        (.tcons (v# 9) .tnil))))))))))))))

theorem emExpIR_eval {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    (emExpIR kerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      ((emExpP ker x).1, (emExpP ker x).2.1, (emExpP ker x).2.2.1, (emExpP ker x).2.2.2, ()) := by
  unfold Ker64IR.Eval at hk
  simp only [emExpIR, emExpP, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]

/-- Bit-XOR sign flip equals `emFin`. -/
theorem emFin_xor (x y : Binary64) (K : BitVec 64) :
    (ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + K) ^^^
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64)).toNat) : Binary64) =
      emFin x K y := by
  unfold emFin
  set w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + K
  set r : Binary64 := ExecFloat.Binary.ofNatBits w.toNat
  have hr : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) = w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ w.isLt,
      Nat.mod_eq_of_lt w.isLt]
  have h := Mathri.F64.sp64_sgn r x
  unfold Mathri.F64.a64Sgn Mathri.F64.wSgn64 Mathri.F64.bits64 at h
  rw [hr] at h
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Mathri.F64.toNatBits_lt64 x)]
  rfl

/-- `p0`'s polynomial path on `x` on top of the context. -/
def emPolyP0IR (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [w, l, s, x, …]
  .unpack (emPolyIR horIR loIR) (.add64 (v# 2) (v# 1))

/-- `p0`'s exp path on `x` on top of the context. -/
def emExpP0IR (kerIR : Ker64IR) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [K, w, l, s, x, …]
  .unpack (emExpIR kerIR)
    (.note (.rem "Round s + l, multiply by 2^ie in the exponent field, take the sign of x.") <|
     .ofBits64 (.xor (.iadd (.bits64 (.add64 (v# 3) (v# 2))) (v# 0))
      (.and (.bits64 (v# 4)) (.word 0x8000000000000000#64))))

/-- `cr`'s polynomial path on `x` on top of the context. -/
def emPolyCRIR (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [w, l, s, x, …]
  .unpack (emPolyIR horIR loIR)
  -- [lb, w, l, s, x, …]
  (.note (.rem "Ziv's test: s + (l - w) and s + (l + w) round to the same double, else the") <|
   .note (.rem "accurate path (on the word of x).") <|
   .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, w, l, s, x, …]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "u" (.bits64 (v# 5)) (acc _))
    (v# 1))))

/-- `cr`'s exp path on `x` on top of the context. -/
def emExpCRIR (kerIR : Ker64IR) (accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [K, w, l, s, x, …]
  .unpack (emExpIR kerIR)
  -- [lb, K, w, l, s, x, …]
  (.note (.rem "Ziv's test as in the polynomial path; lb is then scaled by 2^ie and gets the") <|
   .note (.rem "sign of x. Else the accurate path of the sign of x.") <|
   .let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 1)))
  -- [ub, lb, K, w, l, s, x, …]
  (.let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 2)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    -- [u, ub, lb, K, w, l, s, x, …]
    (.let_ "u" (.bits64 (v# 6))
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) (accP _) (accN _)))
    (.ofBits64 (.xor (.iadd (.bits64 (v# 1)) (v# 2))
      (.and (.bits64 (v# 6)) (.word 0x8000000000000000#64)))))))

/-- `p0`. -/
def em64Fn (kerIR : Ker64IR) (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, em64IRG (fun {_} => emPolyP0IR horIR loIR) (fun {_} => emExpP0IR kerIR)⟩

/-- `cr`. -/
def em64CRFn (kerIR : Ker64IR) (horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64)
    (loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64)
    (accS accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, em64IRG (fun {_} => emPolyCRIR horIR loIR accS) (fun {_} => emExpCRIR kerIR accP accN)⟩

section
variable {kerIR : Ker64IR} {ker : Ker64} (hk : Ker64IR.Eval kerIR ker)
  {horIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64} {hor : Binary64 → Binary64}
  (hh : ∀ {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
    (horIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) = hor x)
  {loIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: Γ) .f64}
  {lo : Binary64 → Binary64 → Binary64 → Binary64}
  (hl : ∀ {Γ : List Ty} (x hx x2h : Binary64) (ρ : Env Γ),
    (loIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x2h (.cons hx (.cons x ρ))) =
      lo x hx x2h)
include hk hh hl

theorem em64Fn_run (name : String) (x : Binary64) :
    (em64Fn kerIR horIR loIR name).run x = em64F ker hor lo x := by
  refine em64IRG_eval (fun {Γ} a ρ => ?_) (fun {Γ} a ρ => ?_) x
  · simp only [emPolyP0IR, Exp.evalP, emPolyIR_eval hh hl, Env.pushT, List.reverseAux, Env.get]
    rfl
  · simp only [emExpP0IR, Exp.evalP, emExpIR_eval hk, Env.pushT, List.reverseAux, Env.get, emFin_xor]
    rfl

theorem em64CRFn_run {accS accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accSF accPF accNF : BitVec 64 → Binary64} (hS : AccIR accS accSF) (hP : AccIR accP accPF)
    (hN : AccIR accN accNF) (name : String) (x : Binary64) :
    (em64CRFn kerIR horIR loIR accS accP accN name).run x = em64CRF ker hor lo accSF accPF accNF x := by
  unfold AccIR at hS hP hN
  refine em64IRG_eval (fun {Γ} a ρ => ?_) (fun {Γ} a ρ => ?_) x
  · simp only [emPolyCRIR, emPolyCRF, emZiv, Exp.evalP, emPolyIR_eval hh hl, Env.pushT,
      List.reverseAux, Env.get, decide_eq_true_eq, hS]
    rfl
  · simp only [emExpCRIR, Exp.evalP, emExpIR_eval hk, Env.pushT,
      List.reverseAux, Env.get, decide_eq_true_eq, hP, hN, emFin_xor]
    rfl

end

end Mathri.Expm1
