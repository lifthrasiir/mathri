/-
The binary64 powers: the Lean model of the core shared by `pow`, `pown` and `powr` (`pdMag`), on
the magnitude word `ax` of `x` (finite, nonzero) and the exponent `y` as a binary64:

    (h, l)   = log2|x|              the kernel of `log2_cr` (`Mathri.Log2.l64Ker`), 37·2^-69
    hn, ln   = h + l, (h - hn) + l  renormalized: hn + ln = h + l
    th, tl   = y·hn, fma(y, hn, -th) + y·ln
    th ≥ 1024 + 2^-41            → +∞      (the exponent is above 1024)
    th ≤ -1075                   → +0      (below -1075 + 2^-40)
    otherwise                    → 2^(th + tl): the kernel of `exp2` on `th`, corrected for `tl`
                                   (`Mathri.Pow.pdFl`), then `Y = RN(th' + fl')` scaled by
                                   `2^ie`: by the word from -1020 up to 1022, through `2^(ie-1)`
                                   and `·2` above (it may overflow), through `2^(ie+64)` and
                                   `·2^-64` below (`Mathri.Pow.pd_normal`, `pd_top`, `pd_sub`)
-/
module

public import Mathri.F64.Word
public import Mathri.Pow.F64.Kernel
public import Mathri.Pow.F64.Scale
public import Mathri.Log2.F64.Fn
public import Mathri.Exp2.F64.Fn

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval l64KerN_main)
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words e64Ker wM64 e64KerIR e64KerIR_eval)
open Mathri.Log2 (L64Words l64Ker l64Pre l64KerIR l64KerIR_eval wMinN w1076 w1024 w2p52)

variable {nf : Bool}

/-- `1024 + 2^-41`, `-1075`, `-1020` and `1022`. -/
def w1024p : Nat := 0x4090000000000002
def wM1075 : Nat := 0xc090cc0000000000
def wM1020 : Nat := 0xc08fe00000000000
def w1022 : Nat := 0x408ff00000000000

/-! ## The exponent -/

/-- `log2|x|` as `(h, l)`. -/
abbrev pdLog (nf : Bool) (L : L64Words) (ax : BitVec 64) : Binary64 × Binary64 :=
  l64KerN nf L (l64Pre (ofW64 ax)).1 (l64Pre (ofW64 ax)).2.1

def pdHn (nf : Bool) (L : L64Words) (ax : BitVec 64) : Binary64 := (pdLog nf L ax).1 + (pdLog nf L ax).2

def pdLn (nf : Bool) (L : L64Words) (ax : BitVec 64) : Binary64 :=
  ((pdLog nf L ax).1 - pdHn nf L ax) + (pdLog nf L ax).2

/-- `th = y·hn`. -/
def pdTh (nf : Bool) (L : L64Words) (ax : BitVec 64) (y : Binary64) : Binary64 := y * pdHn nf L ax

/-- `tl = (y·hn - th) + y·ln`, the first term by `pdTP`. -/
def pdTl (nf : Bool) (L : L64Words) (ax : BitVec 64) (y : Binary64) : Binary64 :=
  pdTP nf y (pdHn nf L ax) (pdTh nf L ax y) + y * pdLn nf L ax

/-! ## The power of two -/

/-- `Y = RN(th' + fl')`. -/
def pdY (nf : Bool) (E : E64Words) (th tl : Binary64) : Binary64 := (pdEK nf E th).1 + pdFl nf E th tl

/-- The word of `Y` plus `ie·2^52`. -/
def pdW (nf : Bool) (E : E64Words) (th tl : Binary64) : BitVec 64 :=
  word64 (pdY nf E th tl) + (((pdEK nf E th).2.2 >>> 12) <<< 52)

/-- `Y·2^ie`, by one of the three ways. -/
def pdScale (nf : Bool) (E : E64Words) (th tl : Binary64) : Binary64 :=
  if decide (th < d64 wM1020) then ofW64 (pdW nf E th tl + 0x0400000000000000#64) * d64 wM64
  else if decide (th < d64 w1022) then ofW64 (pdW nf E th tl)
  else ofW64 (pdW nf E th tl + 0xfff0000000000000#64) * d64 wTwo64

/-- **The core**: `|x|^y`, for the magnitude word `ax` of a finite nonzero `x`. -/
def pdMag (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) : Binary64 :=
  if decide (pdTh nf L ax y < d64 w1024p) then
    (if decide (d64 wM1075 < pdTh nf L ax y) then pdScale nf E (pdTh nf L ax y) (pdTl nf L ax y)
      else ofW64 0#64)
  else ofW64 0x7ff0000000000000#64

/-- `pdMag` on words, step by step as its program (`pdMagIR`). -/
def pdMagWord (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  let a := if decide (ax.toNat < wMinN.toNat) then d64 w1076 else d64 w1024
  let x' := if decide (ax.toNat < wMinN.toNat) then ofW64 ax * d64 w2p52 else ofW64 ax
  let r := l64KerN nf L x' a
  let hn := r.1 + r.2
  let ln := (r.1 - hn) + r.2
  let th := y * hn
  let tl := pdTP nf y hn th + y * ln
  if decide (th < d64 w1024p) then
    (if decide (d64 wM1075 < th) then
      let k := pdEK nf E th
      let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
      let W := word64 (k.1 + fl') + ((k.2.2 >>> 12) <<< 52)
      if decide (th < d64 wM1020) then word64 (ofW64 (W + 0x0400000000000000#64) * d64 wM64)
      else if decide (th < d64 w1022) then W
      else word64 (ofW64 (W + 0xfff0000000000000#64) * d64 wTwo64)
    else 0#64)
  else 0x7ff0000000000000#64

/-- `|y| ≥ 2^64` (`ay` at least the word of `2^64`): the result is `1` at `|x| = 1`, else `+∞` or
`+0`, by `|x| < 1` and the sign of `y` (such a `y` is an even integer). -/
def wBig64 : BitVec 64 := 0x43f0000000000000#64

/-- **The core's word**: `|x|^y` for the magnitude word `ax` of a finite nonzero `x` and a finite
`y`, below `2^63` (the mask clears the sign of a zero the scaling may round to). -/
def pdMagW (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  if decide ((word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat) then
    pdMagWord nf L E ax y &&& 0x7fffffffffffffff#64
  else if decide (ax = 0x3ff0000000000000#64) then 0x3ff0000000000000#64
  else if decide ((if decide (ax.toNat < (0x3ff0000000000000#64).toNat) then 1#64 else 0#64) =
      (if decide ((0x7fffffffffffffff#64).toNat < (word64 y).toNat) then 1#64 else 0#64)) then
    0x7ff0000000000000#64
  else 0#64

/-! ## Integer exponents, from the word -/

/-- `s = (1075 - be) mod 64` for the biased exponent `be` of the word `ay`. -/
def yShiftD (ay : BitVec 64) : BitVec 64 := (1075#64 - (ay >>> 52)) &&& 63#64

/-- The low `s` bits of `ay` are zero. -/
def yFracZeroD (ay : BitVec 64) : Bool :=
  decide ((ay &&& ((1#64 <<< ((yShiftD ay).toNat % 64)) - 1#64)) = 0#64)

/-- `y` (finite, nonzero, magnitude word `ay`) is an integer. -/
def yIntD (ay : BitVec 64) : Bool :=
  if decide ((1074#64).toNat < (ay >>> 52).toNat) then decide ((1074#64).toNat < (ay >>> 52).toNat)
  else if decide ((1022#64).toNat < (ay >>> 52).toNat) then yFracZeroD ay
  else decide ((1022#64).toNat < (ay >>> 52).toNat)

/-- `y` (finite, nonzero, magnitude word `ay`) is not an integer. -/
def yNotIntD (ay : BitVec 64) : Bool :=
  if decide ((ay >>> 52).toNat < (1075#64).toNat) then
    (if decide ((1022#64).toNat < (ay >>> 52).toNat) then
      decide ((0#64).toNat < (ay &&& ((1#64 <<< ((yShiftD ay).toNat % 64)) - 1#64)).toNat)
    else decide ((ay >>> 52).toNat < (1075#64).toNat))
  else decide ((ay >>> 52).toNat < (1075#64).toNat)

theorem yNotIntD_eq (ay : BitVec 64) : yNotIntD ay = if yIntD ay then false else true := by
  unfold yNotIntD yIntD yFracZeroD
  generalize ay &&& ((1#64 <<< ((yShiftD ay).toNat % 64)) - 1#64) = m
  generalize (ay >>> 52).toNat = e
  have hz : decide ((0#64).toNat < m.toNat) = !decide (m = 0#64) := by
    rw [Bool.eq_iff_iff]
    simp [BitVec.toNat_eq, Nat.pos_iff_ne_zero]
  rw [hz]
  simp only [BitVec.toNat_ofNat]
  by_cases h1 : e < 1075 <;> by_cases h2 : 1022 < e <;> by_cases h3 : 1074 < e <;>
    simp [h1, h2, h3] <;> omega

/-- `y` (finite, nonzero, magnitude word `ay`) is an odd integer. -/
def yOddD (ay : BitVec 64) : Bool :=
  if decide ((ay >>> 52).toNat < (1076#64).toNat) then
    (if decide ((1022#64).toNat < (ay >>> 52).toNat) then
      (if yFracZeroD ay then decide (((ay >>> ((yShiftD ay).toNat % 64)) &&& 1#64) = 1#64)
        else yFracZeroD ay)
    else decide ((1022#64).toNat < (ay >>> 52).toNat))
  else decide ((ay >>> 52).toNat < (1076#64).toNat)

/-! ## The shells -/

/-- `pow(x, y)` around the core `mag ax y`. -/
def powG (mag : BitVec 64 → Binary64 → BitVec 64) (x y : Binary64) : Binary64 :=
  let ux := word64 x
  let uy := word64 y
  let ax := ux &&& 0x7fffffffffffffff#64
  let ay := uy &&& 0x7fffffffffffffff#64
  if decide (ay.toNat < (1#64).toNat) then ofW64 0x3ff0000000000000#64
  else if decide (ux = 0x3ff0000000000000#64) then ofW64 0x3ff0000000000000#64
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then ofW64 0x7ff8000000000000#64
  else if decide ((0x7ff0000000000000#64).toNat < ay.toNat) then ofW64 0x7ff8000000000000#64
  else
    let yneg := decide ((0x7fffffffffffffff#64).toNat < uy.toNat)
    let xneg := decide ((0x7fffffffffffffff#64).toNat < ux.toNat)
    let fy := decide (ay.toNat < (0x7ff0000000000000#64).toNat)
    -- `y` finite and an odd integer
    let yo := if fy then yOddD ay else fy
    if decide (ax.toNat < (1#64).toNat) then
      (if yneg then
          (if yo then ofW64 ((ux &&& 0x8000000000000000#64) ||| 0x7ff0000000000000#64)
            else ofW64 0x7ff0000000000000#64)
        else (if yo then x else ofW64 0#64))
    else if decide (ax = 0x7ff0000000000000#64) then
      (if (if xneg then yo else xneg) then
          (if yneg then ofW64 0x8000000000000000#64 else ofW64 0xfff0000000000000#64)
        else (if yneg then ofW64 0#64 else ofW64 0x7ff0000000000000#64))
    else if fy then
      (if (if xneg then yNotIntD ay else xneg) then ofW64 0x7ff8000000000000#64
        else ofW64 (mag ax y |||
          (if (if xneg then yo else xneg) then 0x8000000000000000#64 else 0#64)))
    else if decide (ax = 0x3ff0000000000000#64) then ofW64 0x3ff0000000000000#64
    else if decide ((if decide (ax.toNat < (0x3ff0000000000000#64).toNat) then 1#64 else 0#64) =
        (if yneg then 1#64 else 0#64)) then ofW64 0x7ff0000000000000#64
    else ofW64 0#64

/-- `powr(x, y)` around the core `mag ax y`. -/
def powrG (mag : BitVec 64 → Binary64 → BitVec 64) (x y : Binary64) : Binary64 :=
  let ux := word64 x
  let uy := word64 y
  let ax := ux &&& 0x7fffffffffffffff#64
  let ay := uy &&& 0x7fffffffffffffff#64
  if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then ofW64 0x7ff8000000000000#64
  else if decide ((0x7ff0000000000000#64).toNat < ay.toNat) then ofW64 0x7ff8000000000000#64
  else if decide ((0x8000000000000000#64).toNat < ux.toNat) then ofW64 0x7ff8000000000000#64
  else
    let yneg := decide ((0x7fffffffffffffff#64).toNat < uy.toNat)
    let yz := decide (ay.toNat < (1#64).toNat)
    if decide (ax.toNat < (1#64).toNat) then
      (if yz then ofW64 0x7ff8000000000000#64
        else if yneg then ofW64 0x7ff0000000000000#64 else ofW64 0#64)
    else if decide (ax = 0x7ff0000000000000#64) then
      (if yz then ofW64 0x7ff8000000000000#64
        else if yneg then ofW64 0#64 else ofW64 0x7ff0000000000000#64)
    else if yz then ofW64 0x3ff0000000000000#64
    else if decide (ay.toNat < (0x7ff0000000000000#64).toNat) then
      (if decide (ax = 0x3ff0000000000000#64) then ofW64 0x3ff0000000000000#64
        else ofW64 (mag ax y))
    else if decide (ax = 0x3ff0000000000000#64) then ofW64 0x7ff8000000000000#64
    else if decide ((if decide (ax.toNat < (0x3ff0000000000000#64).toNat) then 1#64 else 0#64) =
        (if yneg then 1#64 else 0#64)) then ofW64 0x7ff0000000000000#64
    else ofW64 0#64

/-! ## The programs -/

/-- The core on `|y| < 2^64`, context `[y, ax]`: the word of `pdMag`. -/
def pdMagIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.f64, .u64] .u64 :=
  -- a: [y, ax]
  .note (.rem "|x|^y = 2^(y log2|x|) for finite nonzero x. A subnormal |x| is scaled by 2^52,") <|
  .note (.rem "and the exponent offset a of the log2 kernel is adjusted") <|
  .let_ "a" (.ite (.ult (v# 1) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- x': [a, y, ax]
  (.let_ "xp" (.ite (.ult (v# 2) (.word wMinN)) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64 (v# 2)))
  -- [x', a, y, ax]
  (.note (.rem "(h, l) ~ log2|x| as a double-double") <|
   .unpack (names := ["h", "l"]) (l64KerNIR nf L)
  -- hn: [l, h, x', a, y, ax]
  (.note (.rem "Renormalize: hn + ln = h + l") <| .let_ "hn" (.add64 (v# 1) (v# 0))
  -- ln: [hn, l, h, x', a, y, ax]
  (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- th: [ln, hn, l, h, x', a, y, ax]
  (.note (.rem "\nProduct: th + tl ~ y log2|x|, tl with the rounding error of y*hn") <|
   .let_ "th" (.mul64 (v# 6) (v# 1))
  -- tl: [th, ln, hn, l, h, x', a, y, ax]
  (.let_ "tl" (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
  -- [tl, th, ln, hn, l, h, x', a, y, ax]
  (.note (.rem "\nth >= 1024 + 2^-41 overflows; th <= -1075 underflows to +0") <|
   .ite (.lt64 (v# 1) (.f64 w1024p))
    (.ite (.lt64 (.f64 wM1075) (v# 1))
      -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
      (.let_ "" (v# 1)
      (.note (.rem "exp2 kernel on th: 2^th = 2^ie (thp + fl), ie held in sb above bit 12") <|
       .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, …]
      (.note (.rem "Apply tl: 2^(th + tl) ~ 2^th (1 + tl log 2)") <|
       .let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- W: [fl', sb, fl, th', th, tl, …]
      (.note (.rem "Word of thp + flp rounded, with ie added to its exponent field") <|
       .let_ "W" (.iadd (.bits64 (.add64 (v# 3) (v# 0))) (.shl (.shr (v# 1) 12) 52))
      -- [W, fl', sb, fl, th', th, tl, …]
      (.note (.rem "\nBelow -1020: build 2^(ie + 64),") <|
       .note (.rem "then scale by 2^-64 (the result may be subnormal)") <|
       .ite (.lt64 (v# 5) (.f64 wM1020))
        (.let_ "z" (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0x0400000000000000#64))) (.f64 wM64))
          -- a result below `2^-1022` raises underflow (its operations may be exact)
          (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wMinN))
            (.flag .underflow (.f64 1) (.bits64 (v# 0))) (.bits64 (v# 0))))
        (.note (.rem "From 1022 up: build 2^(ie - 1), then double (it may overflow)") <|
         .ite (.lt64 (v# 5) (.f64 w1022)) (v# 0)
          (.bits64 (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0xfff0000000000000#64)))
            (.f64 wTwo64)))))))))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64)))))))))

/-- The whole core, context `[y, ax]`: `|y| ≥ 2^64` first. -/
def pdMagWIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.f64, .u64] .u64 :=
  .note (.rem "|x|^y as a word without sign, for finite nonzero |x| (word ax) and finite y") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wBig64))
    (.and (pdMagIR nf L E) (.word 0x7fffffffffffffff#64))
    (.note (.rem "\n|y| >= 2^64 (an even integer): 1 for |x| = 1, else") <|
     .note (.rem "+inf or +0 by |x| < 1 and the sign of y") <|
     .ite (.eq (v# 1) (.word 0x3ff0000000000000#64)) (.word 0x3ff0000000000000#64)
    (.ite (.eq (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 0))) (.word 1#64) (.word 0#64)))
      (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))
      (.flag .underflow (.f64 1) (.word 0#64))))

/-- The call of the core on `(ax, y)`, as the C function `name`. -/
def pdCallIR (nf : Bool) (name : String) (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64)
    (y : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .f64]) (params := ["ax", "y"]) name .hot (pdMagWIR nf L E)
    (.tcons ax (.tcons y .tnil))

/-- `yFracZeroD`, `yIntD` and `yOddD` on `ay`: the context `[s, be, ay, …]` after two lets. -/
def yFracZeroDIR {Γ : List Ty} : Exp (.u64 :: .u64 :: .u64 :: Γ) .bool :=
  .eq (.and (v# 2) (.isub (.shlv (.word 1#64) (v# 0)) (.word 1#64))) (.word 0#64)

def yNotIntDIR {Γ : List Ty} (ay : Exp Γ .u64) : Exp Γ .bool :=
  .note (.rem "y is not an integer: be its exponent field,") <|
  .note (.rem "s = 1075 - be its number of fraction bits") <|
  .let_ "ay" ay (.let_ "be" (.shr (v# 0) 52)
    (.let_ "s" (.and (.isub (.word 1075#64) (v# 0)) (.word 63#64))
    (.ite (.ult (v# 1) (.word 1075#64))
      (.ite (.ult (.word 1022#64) (v# 1))
        (.ult (.word 0#64) (.and (v# 2) (.isub (.shlv (.word 1#64) (v# 0)) (.word 1#64))))
        (.ult (v# 1) (.word 1075#64)))
      (.ult (v# 1) (.word 1075#64)))))

def yOddDIR {Γ : List Ty} (ay : Exp Γ .u64) : Exp Γ .bool :=
  .note (.rem "y is an odd integer: the s = 1075 - be fraction") <|
  .note (.rem "bits are 0 and the bit above them is 1") <|
  .let_ "ay" ay (.let_ "be" (.shr (v# 0) 52)
    (.let_ "s" (.and (.isub (.word 1075#64) (v# 0)) (.word 63#64))
    (.ite (.ult (v# 1) (.word 1076#64))
      (.ite (.ult (.word 1022#64) (v# 1))
        (.ite yFracZeroDIR (.eq (.and (.shrv (v# 2) (v# 0)) (.word 1#64)) (.word 1#64)) yFracZeroDIR)
        (.ult (.word 1022#64) (v# 1)))
      (.ult (v# 1) (.word 1076#64)))))

/-- `pow`, in the context `[y, x]`, with the core `mag` on `(ax, y)`. -/
def powIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64) : Exp [.f64, .f64] .f64 :=
  -- ux: [y, x]; uy: [ux, y, x]; ax: [uy, ux, y, x]; ay: [ax, uy, ux, y, x]
  .note (.rem "pow(x, y), the special cases of C's Annex F first. ax = |x|, ay = |y| as words") <|
  .let_ "ux" (.bits64 (v# 1))
  (.let_ "uy" (.bits64 (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  -- [ay, ax, uy, ux, y, x]
  (.note (.rem "pow(x, +-0) = 1 and pow(1, y) = 1, even for NaN") <|
   .ite (.ult (v# 0) (.word 1#64)) (.ofBits64 (.word 0x3ff0000000000000#64))
  (.ite (.eq (v# 3) (.word 0x3ff0000000000000#64)) (.ofBits64 (.word 0x3ff0000000000000#64))
  (.note (.rem "NaN arguments give NaN") <|
   .ite (.ult (.word 0x7ff0000000000000#64) (v# 1)) (.ofBits64 (.word 0x7ff8000000000000#64))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64))
  -- yneg: [ay, ax, uy, ux, y, x]
  (.note (.rem "\nyneg, xneg: sign bits. fy: y is finite. yo: y is an odd integer") <|
   .let_ "yneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  -- xneg: [yneg, ay, ax, uy, ux, y, x]
  (.let_ "xneg" (.ult (.word 0x7fffffffffffffff#64) (v# 4))
  -- fy: [xneg, yneg, ay, ax, uy, ux, y, x]
  (.let_ "fy" (.ult (v# 2) (.word 0x7ff0000000000000#64))
  -- yo: [fy, xneg, yneg, ay, ax, uy, ux, y, x]
  (.let_ "yo" (.ite (v# 0) (yOddDIR (v# 3)) (v# 0))
  -- [yo, fy, xneg, yneg, ay, ax, uy, ux, y, x]
  (.note (.rem "x = +-0: infinity for y < 0, else 0; the sign of x for odd integer y") <|
   .ite (.ult (v# 5) (.word 1#64))
    -- divide-by-zero for finite `y` only: `pow(±0, -∞) = +∞` raises nothing
    (.ite (v# 3)
      (.ite (v# 0)
        (.flag .divByZero (v# 9)
          (.ofBits64 (.or (.and (v# 7) (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64))))
        (.ite (v# 1) (.flag .divByZero (v# 9) (.ofBits64 (.word 0x7ff0000000000000#64)))
          (.ofBits64 (.word 0x7ff0000000000000#64))))
      (.ite (v# 0) (v# 9) (.ofBits64 (.word 0#64))))
  (.note (.rem "x = +-inf: 0 for y < 0, else infinity; negative for x < 0 and odd integer y") <|
   .ite (.eq (v# 5) (.word 0x7ff0000000000000#64))
    (.ite (.ite (v# 2) (v# 0) (v# 2))
      (.ite (v# 3) (.ofBits64 (.word 0x8000000000000000#64)) (.ofBits64 (.word 0xfff0000000000000#64)))
      (.ite (v# 3) (.ofBits64 (.word 0#64)) (.ofBits64 (.word 0x7ff0000000000000#64))))
  (.note (.rem "\nFinite y: a negative x needs an integer y; the core computes |x|^y") <|
   .ite (v# 1)
    (.ite (.ite (v# 2) (yNotIntDIR (v# 4)) (v# 2))
      (.flag .invalid (v# 9) (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.ofBits64 (.or (mag (v# 5) (v# 8))
        (.ite (.ite (v# 2) (v# 0) (v# 2)) (.word 0x8000000000000000#64) (.word 0#64)))))
  (.note (.rem "y = +-inf: 1 for |x| = 1, else +inf where (|x| < 1) agrees with (y < 0),") <|
   .note (.rem "else +0") <|
   .ite (.eq (v# 5) (.word 0x3ff0000000000000#64)) (.ofBits64 (.word 0x3ff0000000000000#64))
  (.ite (.eq (.ite (.ult (v# 5) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
      (.ite (v# 3) (.word 1#64) (.word 0#64)))
    (.ofBits64 (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0#64))))))))))))))))))

/-- `powr`, in the context `[y, x]`. -/
def powrIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64) :
    Exp [.f64, .f64] .f64 :=
  .note (.rem "powr(x, y) = exp(y log x), defined for x >= 0. ax = |x|, ay = |y| as words") <|
  .let_ "ux" (.bits64 (v# 1))
  (.let_ "uy" (.bits64 (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  -- [ay, ax, uy, ux, y, x]
  (.note (.rem "NaN arguments give NaN; x < 0 is invalid") <|
   .ite (.ult (.word 0x7ff0000000000000#64) (v# 1)) (.ofBits64 (.word 0x7ff8000000000000#64))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64))
  (.ite (.ult (.word 0x8000000000000000#64) (v# 3))
    (.flag .invalid (v# 5) (.ofBits64 (.word 0x7ff8000000000000#64)))
  -- yneg: [ay, ax, uy, ux, y, x]; yz: [yneg, …]
  (.note (.rem "yneg: sign of y. yz: y = +-0") <|
   .let_ "yneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "yz" (.ult (v# 1) (.word 1#64))
  -- [yz, yneg, ay, ax, uy, ux, y, x]
  (.note (.rem "\nx = +-0: invalid for y = 0, +inf for y < 0, else +0") <|
   .ite (.ult (v# 3) (.word 1#64))
    (.ite (v# 0) (.flag .invalid (v# 7) (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.ite (v# 1)
        -- divide-by-zero for finite `y` only: `powr(±0, -∞) = +∞` raises nothing
        (.ite (.ult (v# 2) (.word 0x7ff0000000000000#64))
          (.flag .divByZero (v# 7) (.ofBits64 (.word 0x7ff0000000000000#64)))
          (.ofBits64 (.word 0x7ff0000000000000#64)))
        (.ofBits64 (.word 0#64))))
  (.note (.rem "x = +inf: invalid for y = 0, +0 for y < 0, else +inf") <|
   .ite (.eq (v# 3) (.word 0x7ff0000000000000#64))
    (.ite (v# 0) (.flag .invalid (v# 7) (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.ite (v# 1) (.ofBits64 (.word 0#64)) (.ofBits64 (.word 0x7ff0000000000000#64))))
  (.note (.rem "y = +-0: 1") <| .ite (v# 0) (.ofBits64 (.word 0x3ff0000000000000#64))
  (.note (.rem "Finite y: the core computes x^y") <|
   .ite (.ult (v# 2) (.word 0x7ff0000000000000#64))
    (.ite (.eq (v# 3) (.word 0x3ff0000000000000#64)) (.ofBits64 (.word 0x3ff0000000000000#64))
      (.ofBits64 (mag (v# 3) (v# 6))))
  (.note (.rem "\ny = +-inf: invalid for x = 1, else +inf or +0 by x < 1 and the sign of y") <|
   .ite (.eq (v# 3) (.word 0x3ff0000000000000#64))
    (.flag .invalid (v# 7) (.ofBits64 (.word 0x7ff8000000000000#64)))
  (.ite (.eq (.ite (.ult (v# 3) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
      (.ite (v# 1) (.word 1#64) (.word 0#64)))
    (.ofBits64 (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0#64))))))))))))))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

theorem yNotIntDIR_eval {Γ : List Ty} (ay : Exp Γ .u64) (ρ : Env Γ) :
    (yNotIntDIR ay).evalP pool ρ = yNotIntD (ay.evalP pool ρ) := by
  simp only [yNotIntDIR, yNotIntD, yShiftD, Exp.evalP, Env.get]
  rfl

theorem yOddDIR_eval {Γ : List Ty} (ay : Exp Γ .u64) (ρ : Env Γ) :
    (yOddDIR ay).evalP pool ρ = yOddD (ay.evalP pool ρ) := by
  simp only [yOddDIR, yOddD, yFracZeroDIR, yFracZeroD, yShiftD, Exp.evalP, Env.get]
  rfl

/-- The core's call, for any body (the kernel then never unfolds it). -/
theorem pdCall_eval (name : String) (B : Exp [.f64, .u64] .u64) {Γ : List Ty} {params : List String}
    (ax : Exp Γ .u64) (y : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.call (ps := [.u64, .f64]) name .hot B (.tcons ax (.tcons y .tnil)) params).evalP pool ρ =
      B.evalP pool (.cons (y.evalP pool ρ) (.cons (ax.evalP pool ρ) .nil)) := rfl

end

/-- The core's model, for the shells. -/
abbrev PdMagOK (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64)
    (magF : BitVec 64 → Binary64 → BitVec 64) : Prop :=
  ∀ {Γ' : List Ty} (ax : Exp Γ' .u64) (y : Exp Γ' .f64) (ρ : Env Γ'),
    (mag ax y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magF (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)

theorem powIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64}
    {magF : BitVec 64 → Binary64 → BitVec 64} (hm : PdMagOK mag magF) (x y : Binary64) :
    (powIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powG magF x y := by
  simp only [powIR, Exp.evalP, Env.get, hm, yOddDIR_eval, yNotIntDIR_eval, ite_self]
  simp only [powG, word64, ofW64]

theorem powrIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64}
    {magF : BitVec 64 → Binary64 → BitVec 64} (hm : PdMagOK mag magF) (x y : Binary64) :
    (powrIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrG magF x y := by
  simp only [powrIR, Exp.evalP, Env.get, hm, ite_self]
  rfl

end Mathri.Pow
