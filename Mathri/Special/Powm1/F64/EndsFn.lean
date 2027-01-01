/-
The binary64 `powm1` with FMA in round-to-nearest (`powm1E`), with the tiny and the huge exponents on one path. With
`th + tl ≈ y·log2 |x|` as in `Mathri.Special.Powm1.F64.core`, for a finite `x ≠ 0` and `0 < |y| < 2^1012`, `x > 0` or `|y| ≥ 2^53`
(an even integer):

    2^-3 ≤ |th| < 2^6              `mid`
    2^-30 ≤ |th| < 2^-3            `near`
    |th| < 2^-30                   y·(g + (d + g·(y·g/2))) for g + d = log |x|, `y` scaled by 2^600, also where the
                                   result is subnormal
    |th| ≥ 1100                    +∞ or -1

The last two are `endsP`, without a branch between them: which of the two a pair of any magnitudes takes cannot be predicted.
Everything else is `slow`, which takes every pair.
-/
module

public import Mathri.Special.Powm1.F64.Fn
public import Mathri.Special.Powm1.F64.AnyFn

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Pow Mathri.Log
open Mathri.Exp2 (E64Words)
open Mathri.Log2 (L64Words wMinN w1076 w1024 w2p52 l64KerN l64KerNIR)
open Any (wUp wDn wHugeT)

/-- `log2`'s kernel on `a = |x|` by its word: `h + l ≈ log2 a`, not normalised. -/
def logRaw (L : L64Words) (ax : BitVec 64) : Binary64 × Binary64 :=
  l64KerN false L (if decide (ax.toNat < wMinN.toNat) then ofW64 ax * d64 w2p52 else ofW64 ax)
    (if decide (ax.toNat < wMinN.toNat) then d64 w1076 else d64 w1024)

/-- `y·(g + (d + G·(y·G/2)))` for `g + d = (h + l)·log 2` and `G = hn·log 2`, rounded: the head `g` is not normalised. -/
def tinyE (y h l hn : Binary64) : Binary64 :=
  let g := h * d64 wLnH
  let d := ExecFloat.Binary.fma h (d64 wLnH) (-g) + (h * d64 wLnL + l * d64 wLnH)
  let G := hn * d64 wLnH
  let c := d + G * ((y * d64 wHalf) * G)
  let Y := y * d64 wUp
  let p := Y * g
  (p + ExecFloat.Binary.fma Y c (ExecFloat.Binary.fma Y g (-p))) * d64 wDn

/-- The two ends. -/
def endsP (y h l hn th : Binary64) : Binary64 :=
  if decide ((absWd th).toNat < wTiny.toNat) then
    tinyE (if decide ((absWd y).toNat < wY64.toNat) then y else d64 0) h l hn
  else if decide ((word64 y ^^^ word64 h).toNat < (0x8000000000000000#64).toNat) then ofW64 0x7ff0000000000000#64
  else d64 wM1

/-- The program where the guard holds; `sl` is the result of `slow`. -/
def coreE (sl : Binary64) (L : L64Words) (E : E64Words) (x y : Binary64) : Binary64 :=
  let r := logRaw L (absWd x)
  let hn := r.1 + r.2
  let ln := (r.1 - hn) + r.2
  let th := y * hn
  let tl := pdTP false y hn th + y * ln
  let w := absWd th
  if decide ((w - wLo).toNat < (wHi - wLo).toNat) then mid false E (d64 wM1) th tl
  else if decide ((w - wTiny).toNat < (wHugeT - wTiny).toNat) then
    (if decide (w.toNat < wLo.toNat) then near false th tl else sl)
  else endsP y r.1 r.2 hn th

/-- `0 < |y| < 2^1012`, `x ≠ 0` finite, and `x > 0` or `|y| ≥ 2^53`. -/
def guardE (x y : Binary64) : Bool :=
  decide ((((if decide ((absWd y - 1#64).toNat < (0x7f2fffffffffffff#64).toNat) then 0#64 else 1#64) |||
      (if decide ((absWd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then 0#64 else 1#64)) |||
    ((word64 x >>> 63) &&& (if decide ((absWd y).toNat < (0x4340000000000000#64).toNat) then 1#64 else 0#64)) : BitVec 64) = 0#64)

/-- `powm1`. -/
def powm1E (L : L64Words) (E : E64Words) (x y : Binary64) : Binary64 :=
  if guardE x y then coreE (slow false L E x y) L E x y else slow false L E x y

/-! ## The program -/

/-- `logRaw` on `[ax, …]`. -/
def logRawIR (L : L64Words) {Γ : List Ty} : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "log2|x| = h + l, from log2's kernel; a subnormal |x| is scaled by 2^52.")
  <| .let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (.ofBits64 (v# 1)) (.f64 w2p52)) (.ofBits64 (v# 1)))
  (l64KerNIR false L))

/-- `endsP` on `[w, th, hn, l, h, y, ay, …]`. -/
def endsPIR {Γ : List Ty} : Exp (.u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: Γ) .f64 :=
  .note (.rem "A tiny or a huge exponent, without a branch between the two: y*log|x|, +inf or -1.") <|
  .flag .overflow (.ite (.ult (.isub (.bits64 (v# 1)) (.word wHugeT)) (.word 0x3f5ed00000000001#64))
    (.f64 0x7fe0000000000000) (.f64 0)) <|
  .let_ "far" (.ite (.ult (.xor (.bits64 (v# 5)) (.bits64 (v# 4))) (.word 0x8000000000000000#64))
    (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 wM1)) <|
  .note (.rem "y is below 2^64 where the exponent is tiny.") <|
  .let_ "ys" (.ite (.ult (v# 7) (.word wY64)) (v# 6) (.f64 0)) <|
  -- [ys, far, w, th, hn, l, h, y, ay]
  .note (.rem "g + d = log|x|, G = g + d rounded, c = d + G*(y*G/2); Y*g + Y*c is the result, Y = 2^600*y.") <|
  .let_ "g" (.mul64 (v# 6) (.f64 wLnH)) <|
  .let_ "d" (.add64 (.fma64 (v# 7) (.f64 wLnH) (.neg64 (v# 0))) (.add64 (.mul64 (v# 7) (.f64 wLnL)) (.mul64 (v# 6) (.f64 wLnH)))) <|
  .let_ "G" (.mul64 (v# 6) (.f64 wLnH)) <|
  .let_ "c" (.add64 (v# 1) (.mul64 (v# 0) (.mul64 (.mul64 (v# 3) (.f64 wHalf)) (v# 0)))) <|
  -- [c, G, d, g, ys, far, w, …]
  .let_ "Y" (.mul64 (v# 4) (.f64 wUp)) <|
  .let_ "p" (.mul64 (v# 0) (v# 4)) <|
  .let_ "t" (.mul64 (.add64 (v# 0) (.fma64 (v# 1) (v# 2) (.fma64 (v# 1) (v# 5) (.neg64 (v# 0))))) (.f64 wDn)) <|
  -- [t, p, Y, c, G, d, g, ys, far, w]
  .ite (.ult (v# 9) (.word wTiny)) (v# 0) (v# 8)

/-- A fallback on `x` and `y`. -/
abbrev Fb := (Γ : List Ty) → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64

/-- `coreE` on `[ay, ax, y, x]`, with the fallback `S`. -/
def coreEIR (S : Fb) (L : L64Words) (E : E64Words) : Exp [.u64, .u64, .f64, .f64] .f64 :=
  .unpack (names := ["h", "l"]) (.let_ "" (v# 1) (logRawIR L)) <|
  -- [l, h, ay, ax, y, x]
  .let_ "hn" (.add64 (v# 1) (v# 0)) <|
  .let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- [ln, hn, l, h, ay, ax, y, x], [th, ln, hn, …], [tl, th, ln, hn, l, h, ay, ax, y, x]
  .note (.rem "th + tl = y*(hn + ln).") <|
  .let_ "th" (.mul64 (v# 6) (v# 1)) <|
  .let_ "tl" (.add64 (pdTPIR false (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1))) <|
  .let_ "w" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  -- [w, tl, th, ln, hn, l, h, ay, ax, y, x]
  .note (.rem "Below |th| = 1/8 the sum cancels.") <|
  .ite (.expect (.ult (.isub (v# 0) (.word wLo)) (.isub (.word wHi) (.word wLo))) true)
    (.let_ "" (.f64 wM1) (.let_ "" (v# 3) (.let_ "" (v# 3) (midIR false E)))) <|
  .ite (.ult (.isub (v# 0) (.word wTiny)) (.isub (.word wHugeT) (.word wTiny)))
    (.ite (.expect (.ult (v# 0) (.word wLo)) true)
      (.let_ "" (v# 2) (.let_ "" (v# 2) (nearCIR false))) (S _ (v# 10) (v# 9)))
    (.let_ "" (v# 7) <| .let_ "" (v# 10) <| .let_ "" (v# 8) <| .let_ "" (v# 8) <| .let_ "" (v# 8) <| .let_ "" (v# 7) <| .let_ "" (v# 6) endsPIR)

/-- `guardE` on `[ay, ax, y, x]`. -/
def guardEIR : Exp [.u64, .u64, .f64, .f64] .bool :=
  .eq (.or
      (.or (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7f2fffffffffffff#64)) (.word 0#64) (.word 1#64))
        (.ite (.ult (.isub (v# 1) (.word 1#64)) (.word 0x7fefffffffffffff#64)) (.word 0#64) (.word 1#64)))
      (.and (.shr (.bits64 (v# 3)) 63) (.ite (.ult (v# 0) (.word 0x4340000000000000#64)) (.word 1#64) (.word 0#64))))
    (.word 0#64)

/-- `powm1` on `[y, x]`, with the fallback `S`. -/
def powm1EIR (S : Fb) (L : L64Words) (E : E64Words) : Exp [.f64, .f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "ay" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "x finite, not 0, 0 < |y| < 2^1012, and x > 0 or y an even integer from 2^53 up.") <|
  .ite (.expect guardEIR true) (coreEIR S L E) (S _ (v# 3) (v# 2))

/-- `slow`, out of line. -/
def slowC (L : L64Words) (E : E64Words) : Fb := fun Γ x y =>
  .call (Γ := Γ) (ps := [.f64, .f64]) "powm1_slow" .cold (slowIR false L E) (.tcons x (.tcons y .tnil))

def powm1EFn (L : L64Words) (E : E64Words) (name : String) : Fn2D := ⟨name, powm1EIR (slowC L E) L E⟩

end Mathri.Special.Powm1.F64
