/-
The core of the correctly rounded binary64 `pow` as a MathriIR program (`pcMagWIR`), on the
magnitude word `ax` of a finite nonzero `x` and a finite `y`, around the accurate path's word
program `acc` (on `W`, `wy`) and the exact path's program `ex` (on `ax`, `y`, which may fail):

    |y| ≥ 2^64                → as `p0` (`+∞`, `+0` or `1`, exactly)
    |y| < 2^-70 (`be < 953`)  → 1
    th, tl as `p0`'s (`Mathri.Pow.pdMagWord`)
    th ≥ 1025                 → +∞
    th ≤ -1076                → +0
    -1021 < th < 1023         → the fast path (`Mathri.Pow.pcLo`, `pcHi`): its word when Ziv's
                                test passes, else the accurate path
    otherwise                 → the accurate path

The accurate path is the cold C function `pow_accurate(W, wy, ax, y)` (`_nofma` without FMA, as
`pow_accurate_word`: `acc` is the double-double mid path with the integer path behind it,
`Mathri.Pow.paMidAccIR`): the word of `acc` on
`W = l64AccW x` and `wy` (`pow_accurate_word`), or, when that word is `paUnd`, the word of the
exact path `pow_exact(ax, y)`, which fails when it cannot decide.

The models are `pcMagW` and `pcMagFails` (`Mathri.Pow.F64.CR.FnEval` proves that the program
computes them).
-/
module

public import Mathri.F64.Word
public import Mathri.Pow.F64.CR.Fast
import Mathri.Pow.F64.CR.Acc
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval l64KerN_main)
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words e64Ker e64KerIR e64KerIR_eval)
open Mathri.Log2 (L64Words l64Ker l64KerIR l64KerIR_eval wMinN w1076 w1024 w2p52)

variable {nf : Bool}

/-! ## Constants -/

def w1025 : Nat := 0x4090040000000000
def wM1076 : Nat := 0xc090d00000000000
def w1023 : Nat := 0x408ff80000000000

/-! ## The program -/

/-- The accurate path's function, on `[y, ax, wy, W]`: the word of `acc` on `W` and `y`'s
significand `Y` and top bits `E` (`paYw`, `paEw`), or, when it is `paUnd`, the exact path's word on
`ax`, `y`; with the exception flags of its result. -/
def pcAccBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) :
    Exp [.f64, .u64, .u64, .u64] .u64 :=
  -- aw: [y, ax, wy, W]
  .note (.rem "The accurate path on x's word and y's sign-exponent and significand.") <|
  .let_ "aw" (.call (ps := [.u64, .u64, .u64]) (params := ["ye", "ym", "xw"])
    (if nf then "pow_accurate_word_nofma" else "pow_accurate_word") .dontCare acc
    (.tcons (.shr (v# 2) 52)
      (.tcons (.or (.and (v# 2) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
      (.tcons (v# 3) .tnil))))
  -- r: [aw, y, ax, wy, W]
  (.note (.rem "Undecided marker: take the exact path.") <|
  .let_ "r" (.ite (.eq (v# 0) (.word wUnd))
      (.call (ps := [.u64, .f64]) (params := ["ax", "y"]) "pow_exact" .dontCare ex
        (.tcons (v# 2) (.tcons (v# 1) .tnil)))
      (v# 0))
  -- [r, aw, …]
  (.note (.rem "Raise the overflow or underflow exception that the result calls for.") <|
  .ite (.ult (.word 0x7fefffffffffffff#64) (v# 0))
    (.flag .overflow (.f64 0x7fe0000000000000) (v# 0))
    -- underflow at or below `2^-1022`: a result of `2^-1022` may be tiny after rounding
    (.ite (.ult (v# 0) (.word 0x0010000000000001#64)) (.flag .underflow (.f64 1) (v# 0)) (v# 0))))

/-- The call of the accurate path on `W`, `wy`, `ax`, `y`. -/
def pcAccIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64)
    {Γ : List Ty} (W wy ax : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64, .f64]) (params := ["xw", "wy", "ax", "y"])
    (if nf then "pow_accurate_nofma" else "pow_accurate")
    .cold (pcAccBodyIR nf acc ex)
    (.tcons W (.tcons wy (.tcons ax (.tcons y .tnil))))

/-- `W` from `x'` and `ax`: the word of `x'` with the top bit set when `x` is subnormal. -/
def pcWIR {Γ : List Ty} (x' : Exp Γ .f64) (ax : Exp Γ .u64) : Exp Γ .u64 :=
  .or (.bits64 x') (.ite (.ult ax (.word wMinN)) (.word 0x8000000000000000#64) (.word 0#64))

/-- The fast path and Ziv's test, on `[tl, th, ln, hn, l, h, x', a, y, ax]`. -/
def pcFastIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64] .u64 :=
  -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
  .note (.rem "2^th = 2^n*(thp + fl): the exponential kernel.") <|
  .let_ "" (v# 1)
  (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
  -- fl': [sb, fl, th', th, tl, …]
  (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
  -- e = th'·E: [fl', sb, fl, th', th, …]
  (.note (.rem "e = the error bound; lb and ub are the two ends of Ziv's test.") <|
  .let_ "e" (.mul64 (v# 3)
      (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63) (.f64 wZ62)))
  -- lb: [e, fl', sb, fl, th', …]
  (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  -- ub: [lb, e, fl', sb, fl, th', …]
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
  -- [ub, lb, e, fl', sb, fl, th', th, tl, th, ln, hn, l, h, x', a, y, ax]
  (.note (.rem "Both ends round alike: scale by 2^n. Else the accurate path.") <|
  .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
    (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 4) 12) 52))
    (pcAccIR nf acc ex (pcWIR (v# 14) (v# 17)) (.bits64 (v# 16)) (v# 17) (v# 16))))))))

/-- The core from `th`, `tl` on, context `[tl, th, ln, hn, l, h, x', a, y, ax]`. -/
def pcBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64] .u64 :=
  .note (.rem "th >= 1025 overflows, th <= -1076 underflows to 0. The fast path covers") <|
  .note (.rem "-1021 < th < 1023; the accurate path covers the rest.") <|
  .ite (.lt64 (v# 1) (.f64 w1025))
    (.ite (.lt64 (.f64 wM1076) (v# 1))
      (.ite (.lt64 (.f64 wM1021) (v# 1))
        (.ite (.lt64 (v# 1) (.f64 w1023)) (pcFastIR nf acc ex E)
          (pcAccIR nf acc ex (pcWIR (v# 6) (v# 9)) (.bits64 (v# 8)) (v# 9) (v# 8)))
        (pcAccIR nf acc ex (pcWIR (v# 6) (v# 9)) (.bits64 (v# 8)) (v# 9) (v# 8)))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))

/-- The core on `|y| < 2^64`, context `[y, ax]`. -/
def pcCoreIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (L : L64Words)
    (E : E64Words) : Exp [.f64, .u64] .u64 :=
  .note (.rem "|y| < 2^-70: x^y rounds to 1.") <|
  .ite (.ult (.and (.shr (.bits64 (v# 0)) 52) (.word 2047#64)) (.word 953#64)) (.word 0x3ff0000000000000#64)
  -- a: [y, ax]
  (.note (.rem "Scale a subnormal x by 2^52; a is the exponent offset for the log2 kernel.") <|
  .let_ "a" (.ite (.ult (v# 1) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- x': [a, y, ax]
  (.let_ "xp" (.ite (.ult (v# 2) (.word wMinN)) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64 (v# 2)))
  -- [x', a, y, ax]
  (.note (.rem "(h, l) is log2 x; then th + tl = y*(h + l) is the exponent of the result.") <|
  .unpack (names := ["h", "l"]) (l64KerNIR nf L)
  -- hn: [l, h, x', a, y, ax]
  (.let_ "hn" (.add64 (v# 1) (v# 0))
  -- ln: [hn, l, h, x', a, y, ax]
  (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- th: [ln, hn, l, h, x', a, y, ax]
  (.let_ "th" (.mul64 (v# 6) (v# 1))
  -- tl: [th, ln, hn, l, h, x', a, y, ax]
  (.let_ "tl" (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
  (pcBodyIR nf acc ex E))))))))

/-- The whole core, context `[y, ax]`: `|y| ≥ 2^64` first, as `p0`. -/
def pcMagWIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (L : L64Words)
    (E : E64Words) : Exp [.f64, .u64] .u64 :=
  .note (.rem "|y| < 2^64: the core.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wBig64))
    (.and (pcCoreIR nf acc ex L E) (.word 0x7fffffffffffffff#64))
    (.note (.rem "Huge y: x = 1 gives 1; else +inf or +0 from x vs 1 and y's sign.") <|
    .ite (.eq (v# 1) (.word 0x3ff0000000000000#64)) (.word 0x3ff0000000000000#64)
    (.ite (.eq (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 0))) (.word 1#64) (.word 0#64)))
      (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))
      (.flag .underflow (.f64 1) (.word 0#64))))

/-- The call of the core on `(ax, y)`, as the C function `name`. -/
def pcCallIR (nf : Bool) (name : String) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64)
    (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .f64]) (params := ["ax", "y"]) name .hot (pcMagWIR nf acc ex L E)
    (.tcons ax (.tcons y .tnil))

/-! ## The models -/

/-- The accurate path's word, around the words `accF` of the accurate path and `exF` of the exact
path. -/
def pcAccM (accF : BitVec 64 → BitVec 64 → BitVec 64) (exF : BitVec 64 → Binary64 → BitVec 64)
    (W wy ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  if decide (accF W wy = wUnd) then exF ax y else accF W wy

/-- Where the accurate path fails: its word is `paUnd` and the exact path fails. -/
def pcAccFails (accF : BitVec 64 → BitVec 64 → BitVec 64) (exFails : BitVec 64 → Binary64 → Bool)
    (W wy ax : BitVec 64) (y : Binary64) : Bool :=
  if decide (accF W wy = wUnd) then exFails ax y else false

/-- `x'`: `x` scaled to a normal binary64. -/
def pcX (ax : BitVec 64) : Binary64 :=
  if decide (ax.toNat < wMinN.toNat) then ofW64 ax * d64 w2p52 else ofW64 ax

/-- `W`: the word of `x'`, with the top bit for a subnormal `x`. -/
def pcWW (ax : BitVec 64) : BitVec 64 :=
  word64 (pcX ax) ||| (if decide (ax.toNat < wMinN.toNat) then 0x8000000000000000#64 else 0#64)

/-- `a`: the offset of the exponent for `log2`'s kernel. -/
def pcA (ax : BitVec 64) : Binary64 :=
  if decide (ax.toNat < wMinN.toNat) then d64 w1076 else d64 w1024

/-- `be(y) < 953`: `|y| < 2^-70`. -/
def pcTiny (y : Binary64) : Bool :=
  decide (((word64 y >>> 52) &&& 2047#64).toNat < (953#64).toNat)

/-- The core's word on `|y| < 2^64` from `th`, `tl`, around the accurate path's word `acW`. -/
def pcBodyW (nf : Bool) (E : E64Words) (acW : BitVec 64) (th tl : Binary64) : BitVec 64 :=
  if decide (th < d64 w1025) then
    (if decide (d64 wM1076 < th) then
      (if decide (d64 wM1021 < th) then
        (if decide (th < d64 w1023) then
          (if decide (word64 (pcLo nf E th tl) = word64 (pcHi nf E th tl)) then pcW nf E th tl else acW)
        else acW)
      else acW)
    else 0#64)
  else 0x7ff0000000000000#64

/-- Where the core fails on `|y| < 2^64`, from `th`, `tl`, around the accurate path's `acF`. -/
def pcBodyFails (nf : Bool) (E : E64Words) (acF : Bool) (th tl : Binary64) : Bool :=
  if decide (th < d64 w1025) then
    (if decide (d64 wM1076 < th) then
      (if decide (d64 wM1021 < th) then
        (if decide (th < d64 w1023) then
          (if decide (word64 (pcLo nf E th tl) = word64 (pcHi nf E th tl)) then false else acF)
        else acF)
      else acF)
    else false)
  else false

/-- The core's word on `|y| < 2^64`, around the accurate path's word `acW` on `ax`, `y`. -/
def pcCoreW (nf : Bool) (L : L64Words) (E : E64Words) (acW : BitVec 64 → Binary64 → BitVec 64)
    (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  if pcTiny y then 0x3ff0000000000000#64 else pcBodyW nf E (acW ax y) (pdTh nf L ax y) (pdTl nf L ax y)

/-- Where the core fails on `|y| < 2^64`, around the accurate path's failures `acF`. -/
def pcCoreFails (nf : Bool) (L : L64Words) (E : E64Words) (acF : BitVec 64 → Binary64 → Bool)
    (ax : BitVec 64) (y : Binary64) : Bool :=
  if pcTiny y then false else pcBodyFails nf E (acF ax y) (pdTh nf L ax y) (pdTl nf L ax y)

/-- The whole core's word, as `p0`'s around `pcCoreW`. -/
def pcMagW (nf : Bool) (L : L64Words) (E : E64Words) (acW : BitVec 64 → Binary64 → BitVec 64)
    (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  if decide ((word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat) then
    pcCoreW nf L E acW ax y &&& 0x7fffffffffffffff#64
  else if decide (ax = 0x3ff0000000000000#64) then 0x3ff0000000000000#64
  else if decide ((if decide (ax.toNat < (0x3ff0000000000000#64).toNat) then 1#64 else 0#64) =
      (if decide ((0x7fffffffffffffff#64).toNat < (word64 y).toNat) then 1#64 else 0#64)) then
    0x7ff0000000000000#64
  else 0#64

/-- Where the whole core fails. -/
def pcMagFails (nf : Bool) (L : L64Words) (E : E64Words) (acF : BitVec 64 → Binary64 → Bool)
    (ax : BitVec 64) (y : Binary64) : Bool :=
  if decide ((word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat) then pcCoreFails nf L E acF ax y
  else false

end Mathri.Pow
