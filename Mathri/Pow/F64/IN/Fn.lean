/-
The interval versions of the binary64 powers, `pow_in`, `powr_in` and `pown_in`, as MathriIR
programs and their Lean models.

The core (`pcMagInWIR`, on `ax = |x|` and `y`) is that of `pow_cr` (`Mathri.Pow.pcMagWIR`) with
the ends of `X^y` as one word (`Mathri.F64.InN64`) where `pow_cr` has a rounding:

    y = 1 → [X, X] (exact; `pown(x, 1)` makes it common)
    |y| ≥ 2^64 → [1, 1] for X = 1, else [largest finite, +∞] or [0, 2^-1074]
    |y| < 2^-70 → [1, 1] for X = 1, else [1, 1⁺] when X^y > 1, [1⁻, 1] when X^y < 1
    th ≥ 1025 → [largest finite, +∞];  th ≤ -1076 → [0, 2^-1074]
    -1021 < th < 1023 → the fast path: `y' = th' + fl'`, `d = (th' - y') + fl'`; when
                       `RN(th'·E) < |d|` (`E` the width of `pow_cr`'s test), the word of `y'`
                       scaled by `2^ie`, less one for a negative `d`
    otherwise → the accurate path `pow_accurate_in_word` (`gPowIn`)

The shells are those of `pow`, `powr` and `pown` (`powG`, …) with both ends: the core's word `m`
gives `lo = min(m mod 2^63, largest finite)` and `hi = lo + 1 - ⌊m/2^63⌋` (`decLo64`, `decHi64`),
negated and swapped for a negative result; the special values of Annex F at both ends.
-/
module

public import Mathri.Pow.F64.CR.Fn
public import Mathri.Pow.F64.CR.FnEval
public import Mathri.Pow.F64.FnN
public import Mathri.F64.EndsW
public import Mathri.Pow.F64.IN.LinAcc
public import Mathri.Exp2.F64.IN.Fn
public import Mathri.Pow.F64.IN.Exact

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words absF)
open Mathri.Log2 (L64Words l64KerN l64KerNIR wMinN w1076 w1024 w2p52)

variable {nf : Bool}

/-- The two ends of a binary64 interval program. -/
abbrev Ends64 := Binary64 × Binary64 × Unit

/-! ## The core -/

/-- The accurate path's function, on `[y, ax, wy, W]`: the word `aw` of `acc` on `W` and the word
`wy` (the C function `pow_accurate_in_word`), or, when it names a binary64 near `x^y` (top bit set),
the exact check `ex` (`pxvIR`, the C function `pow_exact_in`) on `aw`, `ax`, `y`, which returns `aw`
or fails. The check is a parameter, as the exact path of `pow_cr`'s core is: proofs about the core
see only what `pxvIR_eval` and `pxvIR_fails` say of it, and the kernel does not walk its program. -/
def pcAccInBodyIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64)
    (ex : Exp [.f64, .u64, .u64] .u64) :
    Exp [.f64, .u64, .u64, .u64] .u64 :=
  -- aw: [y, ax, wy, W]
  .note (.rem "The accurate path on W, with y as a significand Y and sign and exponent E") <|
  .let_ "aw" (.call (ps := [.u64, .u64, .u64]) (params := ["ye", "ym", "xw"])
    (if nf then "pow_accurate_in_word_nofma" else "pow_accurate_in_word") .cold acc
    (.tcons (.shr (v# 2) 52)
      (.tcons (.or (.and (v# 2) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
      (.tcons (v# 3) .tnil))))
  -- [aw, y, ax, wy, W]
  (.note (.rem "\nTop bit of aw set: a binary64 lies near x^y, so check x^y = it exactly") <|
   .ite (.ult (.word 0x7fffffffffffffff#64) (v# 0))
    (.call (ps := [.u64, .u64, .f64]) (params := ["aw", "ax", "y"]) "pow_exact_in" .dontCare ex
      (.tcons (v# 0) (.tcons (v# 2) (.tcons (v# 1) .tnil))))
    (v# 0))

/-- The call of the accurate path on `W`, `wy`, `ax`, `y`, as the C function `pow_accurate_in`. -/
def pcAccInIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64, .u64] .u64)
    {Γ : List Ty} (W wy ax : Exp Γ .u64)
    (y : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64, .f64]) (params := ["W", "wy", "ax", "y"])
    (if nf then "pow_accurate_in_nofma" else "pow_accurate_in") .cold (pcAccInBodyIR nf acc ex)
    (.tcons W (.tcons wy (.tcons ax (.tcons y .tnil))))

/-- The fast path and its test, on `[tl, th, ln, hn, l, h, x', a, y, ax]`. -/
def pcFastInIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64, .u64] .u64)
    (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64] .u64 :=
  -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
  .let_ "" (v# 1)
  (.note (.rem "exp2 kernel on th: 2^th = 2^ie (thp + fl), ie held in sb above bit 12") <|
   .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
  -- fl': [sb, fl, th', th, tl, …]
  (.note (.rem "Apply tl: 2^(th + tl) ~ 2^th (1 + tl log 2)") <|
   .let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
  -- y' = th' + fl': [fl', sb, fl, th', th, …]
  (.note (.rem "yp + d = thp + flp exactly;") <|
   .note (.rem "e = the error bound of the sum (width of Ziv's test)") <|
   .let_ "yp" (.add64 (v# 3) (v# 0))
  -- d = (th' - y') + fl': [y', fl', sb, fl, th', th, …]
  (.let_ "d" (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
  -- e = th'·E: [d, y', fl', sb, fl, th', th, …]
  (.let_ "e" (.mul64 (v# 5)
      (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63) (.f64 wZ62)))
  -- [e, d, y', fl', sb, fl, th', th, tl, th, ln, hn, l, h, x', a, y, ax]
  (.note (.rem "\nNo grid point within e: x^y is strictly inside one interval,") <|
   .note (.rem "yp or yp less one ulp") <|
   .ite (.lt64 (v# 0) (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))))
    (.isub (.iadd (.bits64 (v# 2)) (.shl (.shr (v# 4) 12) 52)) (.shr (.bits64 (v# 1)) 63))
    (pcAccInIR nf acc ex (pcWIR (v# 14) (v# 17)) (.bits64 (v# 16)) (v# 17) (v# 16))))))))

/-- The core from `th`, `tl` on, context `[tl, th, ln, hn, l, h, x', a, y, ax]`. -/
def pcBodyInIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64, .u64] .u64)
    (E : E64Words) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64] .u64 :=
  .note (.rem "th >= 1025: [largest finite, inf]; th <= -1076: [0, 2^-1074].") <|
  .note (.rem "The fast path covers -1021 < th < 1023; the accurate path the rest") <|
  .ite (.lt64 (v# 1) (.f64 w1025))
    (.ite (.lt64 (.f64 wM1076) (v# 1))
      (.ite (.lt64 (.f64 wM1021) (v# 1))
        (.ite (.lt64 (v# 1) (.f64 w1023)) (pcFastInIR nf acc ex E)
          (pcAccInIR nf acc ex (pcWIR (v# 6) (v# 9)) (.bits64 (v# 8)) (v# 9) (v# 8)))
        (pcAccInIR nf acc ex (pcWIR (v# 6) (v# 9)) (.bits64 (v# 8)) (v# 9) (v# 8)))
      (.word 0#64))
    (.word 0x7ff0000000000000#64)

/-- The ends near `1`, context `[y, ax]`: `[1, 1]` for `X = 1`, else `[1, 1⁺]` when `X > 1` and
`y > 0` or `X < 1` and `y < 0`, `[1⁻, 1]` otherwise. -/
def pcOneInIR : Exp [.f64, .u64] .u64 :=
  .note (.rem "|y| < 2^-70: x^y is within one ulp of 1, on the") <|
  .note (.rem "side given by |x| > 1 and the sign of y") <|
  .ite (.eq (v# 1) (.word 0x3ff0000000000000#64)) (.word 0xbff0000000000000#64)
    (.ite (.eq (.ite (.ult (.word 0x3ff0000000000000#64) (v# 1)) (.word 1#64) (.word 0#64))
        (.ite (.ult (.bits64 (v# 0)) (.word 0x8000000000000000#64)) (.word 1#64) (.word 0#64)))
      (.word 0x3ff0000000000000#64) (.word 0x3fefffffffffffff#64))

/-- The core on `|y| < 2^64`, context `[y, ax]`. -/
def pcCoreInIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64, .u64] .u64)
    (L : L64Words) (E : E64Words) :
    Exp [.f64, .u64] .u64 :=
  .note (.rem "(h, l) log2 kernel, then th + tl ~ y log2|x|; very small |y| apart") <|
  .ite (.ult (.and (.shr (.bits64 (v# 0)) 52) (.word 2047#64)) (.word 953#64)) pcOneInIR
  -- a: [y, ax]
  (.note (.rem "A subnormal |x| is scaled by 2^52 and the exponent offset a adjusted") <|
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
  (pcBodyInIR nf acc ex E))))))))

/-- The whole core, context `[y, ax]`: `y = 1`, then `|y| ≥ 2^64` first. -/
def pcMagInWIR (nf : Bool) (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64, .u64] .u64)
    (L : L64Words) (E : E64Words) :
    Exp [.f64, .u64] .u64 :=
  .note (.rem "Core of the interval pow: a word m for |x|^y, the interval") <|
  .note (.rem "[min(m mod 2^63, max finite), that + 1 - (m >> 63)]: top bit set means one point") <|
  .ite (.eq (.bits64 (v# 0)) (.word 0x3ff0000000000000#64)) (.or (v# 1) (.word 0x8000000000000000#64))
  (.note (.rem "\n|y| < 2^64 (y = 1 above: exact [X, X])") <|
   .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wBig64))
    (pcCoreInIR nf acc ex L E)
    (.note (.rem "\n|y| >= 2^64: [1, 1] for |x| = 1, else [largest finite, inf] or [0, 2^-1074]") <|
     .ite (.eq (v# 1) (.word 0x3ff0000000000000#64)) (.word 0xbff0000000000000#64)
    (.ite (.eq (.ite (.ult (v# 1) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 0))) (.word 1#64) (.word 0#64)))
      (.word 0x7ff0000000000000#64) (.word 0#64))))

/-- The call of the core on `(ax, y)`, as the C function `name`. -/
def pcInCallIR (nf : Bool) (name : String) (acc : Exp [.u64, .u64, .u64] .u64) (L : L64Words)
    (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .u64 :=
  .call (ps := [.u64, .f64]) (params := ["ax", "y"]) name .hot (pcMagInWIR nf acc pxvIR L E)
    (.tcons ax (.tcons y .tnil))

/-! ## The core's models -/

/-- The fast path's word, around the accurate path's word `acW`. -/
def pcFastInW (nf : Bool) (E : E64Words) (acW : BitVec 64) (th tl : Binary64) : BitVec 64 :=
  let k := pdEK nf E th
  let y' := k.1 + pdFl nf E th tl
  let d := (k.1 - y') + pdFl nf E th tl
  if decide (k.1 * pcWid nf th < absF d) then
    word64 y' + ((k.2.2 >>> 12) <<< 52) - (word64 d >>> 63)
  else acW

/-- The core's word on `|y| < 2^64` from `th`, `tl`, around the accurate path's word `acW`. -/
def pcBodyInW (nf : Bool) (E : E64Words) (acW : BitVec 64) (th tl : Binary64) : BitVec 64 :=
  if decide (th < d64 w1025) then
    (if decide (d64 wM1076 < th) then
      (if decide (d64 wM1021 < th) then
        (if decide (th < d64 w1023) then pcFastInW nf E acW th tl else acW)
      else acW)
    else 0#64)
  else 0x7ff0000000000000#64

/-- Where `pow_in`'s steps from `th`, `tl` on fail, around the accurate path's failure `acF`. -/
def pcBodyInFails (nf : Bool) (E : E64Words) (acF : Bool) (th tl : Binary64) : Bool :=
  if decide (th < d64 w1025) then
    (if decide (d64 wM1076 < th) then
      (if decide (d64 wM1021 < th) then
        (if decide (th < d64 w1023) then
          (let k := pdEK nf E th
           let y' := k.1 + pdFl nf E th tl
           let d := (k.1 - y') + pdFl nf E th tl
           if decide (k.1 * pcWid nf th < absF d) then false else acF)
        else acF)
      else acF)
    else false)
  else false

/-- The ends near `1`. -/
def pcOneInW (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  if decide (ax = 0x3ff0000000000000#64) then 0xbff0000000000000#64
  else if decide ((if decide ((0x3ff0000000000000#64).toNat < ax.toNat) then 1#64 else 0#64) =
      (if decide ((word64 y).toNat < (0x8000000000000000#64).toNat) then 1#64 else 0#64)) then
    0x3ff0000000000000#64
  else 0x3fefffffffffffff#64

/-- The accurate path's word on `ax`, `y`, around the word `aw` of `acc`: `aw`, or `0` where the
exact check fails. -/
def pcAcInM (aw ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  if decide ((0x7fffffffffffffff#64).toNat < aw.toNat) then (if pxvOK ax y aw then aw else 0#64)
  else aw

/-- Where the accurate path fails, around the word `aw` of `acc`: its top bit is set and the exact
check does not pass. -/
def pcAcInMF (aw ax : BitVec 64) (y : Binary64) : Bool :=
  decide ((0x7fffffffffffffff#64).toNat < aw.toNat) && !pxvOK ax y aw

/-- The accurate path's word on `ax`, `y`. -/
def pcAcInW (pool : ℕ → Binary32) (acc : Exp [.u64, .u64, .u64] .u64) (ax : BitVec 64) (y : Binary64) :
    BitVec 64 :=
  pcAcInM (pcAccF pool acc (pcWW ax) (word64 y)) ax y

/-- Where the accurate path fails on `ax`, `y`. -/
def pcAcInFails (pool : ℕ → Binary32) (acc : Exp [.u64, .u64, .u64] .u64) (ax : BitVec 64)
    (y : Binary64) : Bool :=
  pcAcInMF (pcAccF pool acc (pcWW ax) (word64 y)) ax y

/-- The core's word on `|y| < 2^64`, around the accurate path's word `acW` on `ax`, `y`. -/
def pcCoreInW (nf : Bool) (L : L64Words) (E : E64Words) (acW : BitVec 64 → Binary64 → BitVec 64)
    (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  if pcTiny y then pcOneInW ax y else pcBodyInW nf E (acW ax y) (pdTh nf L ax y) (pdTl nf L ax y)

/-- Where the core fails on `|y| < 2^64`, around the accurate path's failures `acF`. -/
def pcCoreInFails (nf : Bool) (L : L64Words) (E : E64Words) (acF : BitVec 64 → Binary64 → Bool)
    (ax : BitVec 64) (y : Binary64) : Bool :=
  if pcTiny y then false else pcBodyInFails nf E (acF ax y) (pdTh nf L ax y) (pdTl nf L ax y)

/-- The whole core's word. -/
def pcMagInW (nf : Bool) (L : L64Words) (E : E64Words) (acW : BitVec 64 → Binary64 → BitVec 64)
    (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  if decide (word64 y = 0x3ff0000000000000#64) then ax ||| 0x8000000000000000#64
  else if decide ((word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat) then
    pcCoreInW nf L E acW ax y
  else if decide (ax = 0x3ff0000000000000#64) then 0xbff0000000000000#64
  else if decide ((if decide (ax.toNat < (0x3ff0000000000000#64).toNat) then 1#64 else 0#64) =
      (if decide ((0x7fffffffffffffff#64).toNat < (word64 y).toNat) then 1#64 else 0#64)) then
    0x7ff0000000000000#64
  else 0#64

/-- Where the whole core fails. -/
def pcMagInFails (nf : Bool) (L : L64Words) (E : E64Words) (acF : BitVec 64 → Binary64 → Bool)
    (ax : BitVec 64) (y : Binary64) : Bool :=
  if decide (word64 y = 0x3ff0000000000000#64) then false
  else if decide ((word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat) then
    pcCoreInFails nf L E acF ax y
  else false

/-! ## The ends of a word -/

/-- Both ends of one value. -/
def dupE64 (z : Binary64) : Ends64 := (z, z, ())

/-- The ends from the magnitude word `m`, negated and swapped for `neg`. -/
def magE64 (m : BitVec 64) (neg : Bool) : Ends64 :=
  if neg then
    (ofW64 (decHi64 m ||| 0x8000000000000000#64), ofW64 (decLo64 m ||| 0x8000000000000000#64), ())
  else (ofW64 (decLo64 m), ofW64 (decHi64 m), ())

/-- `dupE64` as a program. -/
def dupIR64 {Γ : List Ty} (e : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "z" e (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- `magE64` as a program, on the word `m` and the sign `neg` (in the context after `m`). -/
def magIR64 {Γ : List Ty} (m : Exp Γ .u64) (neg : Exp (.u64 :: Γ) .bool) : Exp Γ (.tup [.f64, .f64]) :=
  -- [m, …]; [neg, m, …]; [a, neg, m, …]
  .let_ "m" m (.let_ "neg" neg (.let_ "a" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  -- lo: [lo, a, neg, m, …]; hi: [hi, lo, a, neg, m, …]
  (.let_ "lo" (.ite (.ult (v# 0) (.word 0x7fefffffffffffff#64)) (v# 0) (.word 0x7fefffffffffffff#64))
  (.let_ "hi" (.isub (.iadd (v# 0) (.word 1#64)) (.shr (v# 3) 63))
    (.ite (v# 3)
      (.tcons (.ofBits64 (.or (v# 0) (.word 0x8000000000000000#64)))
        (.tcons (.ofBits64 (.or (v# 1) (.word 0x8000000000000000#64))) .tnil))
      (.tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (v# 0)) .tnil)))))))

theorem magIR64_eval {Γ : List Ty} (m : Exp Γ .u64) (neg : Exp (.u64 :: Γ) .bool) (ρ : Env Γ) :
    (magIR64 m neg).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magE64 (m.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (neg.evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (m.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) ρ)) := by
  simp only [magIR64, magE64, decHi64, decLo64, Exp.evalP, Env.get]

/-! ## The shells -/

/-- `pow_in(x, y)` around the core `mag ax y`, as its program computes it. -/
def powGIW (mag : BitVec 64 → Binary64 → BitVec 64) (x y : Binary64) : Ends64 :=
  let ux := word64 x
  let uy := word64 y
  let ax := ux &&& 0x7fffffffffffffff#64
  let ay := uy &&& 0x7fffffffffffffff#64
  if decide (ay.toNat < (1#64).toNat) then dupE64 (ofW64 0x3ff0000000000000#64)
  else if decide (ux = 0x3ff0000000000000#64) then dupE64 (ofW64 0x3ff0000000000000#64)
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then dupE64 (ofW64 0x7ff8000000000000#64)
  else if decide ((0x7ff0000000000000#64).toNat < ay.toNat) then dupE64 (ofW64 0x7ff8000000000000#64)
  else
    let yneg := decide ((0x7fffffffffffffff#64).toNat < uy.toNat)
    let xneg := decide ((0x7fffffffffffffff#64).toNat < ux.toNat)
    let fy := decide (ay.toNat < (0x7ff0000000000000#64).toNat)
    -- `y` finite and an odd integer
    let yo := if fy then yOddD ay else fy
    if decide (ax.toNat < (1#64).toNat) then
      (if yneg then
          (if yo then dupE64 (ofW64 ((ux &&& 0x8000000000000000#64) ||| 0x7ff0000000000000#64))
            else dupE64 (ofW64 0x7ff0000000000000#64))
        else (if yo then dupE64 x else dupE64 (ofW64 0#64)))
    else if decide (ax = 0x7ff0000000000000#64) then
      (if (if xneg then yo else xneg) then
          (if yneg then dupE64 (ofW64 0x8000000000000000#64) else dupE64 (ofW64 0xfff0000000000000#64))
        else (if yneg then dupE64 (ofW64 0#64) else dupE64 (ofW64 0x7ff0000000000000#64)))
    else if fy then
      (if (if xneg then yNotIntD ay else xneg) then dupE64 (ofW64 0x7ff8000000000000#64)
        else magE64 (mag ax y) (if xneg then yo else xneg))
    else if decide (ax = 0x3ff0000000000000#64) then dupE64 (ofW64 0x3ff0000000000000#64)
    else if decide ((if decide (ax.toNat < (0x3ff0000000000000#64).toNat) then 1#64 else 0#64) =
        (if yneg then 1#64 else 0#64)) then dupE64 (ofW64 0x7ff0000000000000#64)
    else dupE64 (ofW64 0#64)

/-- `pown_in(x, n)`, as its program computes it. -/
def pownGIW (mag : BitVec 64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : Ends64 :=
  let ux := word64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if decide (n = 0#64) then dupE64 (ofW64 0x3ff0000000000000#64)
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then dupE64 (ofW64 0x7ff8000000000000#64)
  else
    let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
    let odd := decide ((n &&& 1#64) = 1#64)
    let sx := ux &&& 0x8000000000000000#64
    if decide (ax.toNat < (1#64).toNat) then
      (if nneg then (if odd then dupE64 (ofW64 (sx ||| 0x7ff0000000000000#64))
          else dupE64 (ofW64 0x7ff0000000000000#64))
        else (if odd then dupE64 x else dupE64 (ofW64 0#64)))
    else if decide (ax = 0x7ff0000000000000#64) then
      (if nneg then (if odd then dupE64 (ofW64 sx) else dupE64 (ofW64 0#64))
        else (if odd then dupE64 x else dupE64 (ofW64 0x7ff0000000000000#64)))
    else magE64 (mag ax n) (if odd then decide (sx = 0x8000000000000000#64) else odd)

/-- `powr_in(x, y)`, as its program computes it. -/
def powrGIW (mag : BitVec 64 → Binary64 → BitVec 64) (x y : Binary64) : Ends64 :=
  let ux := word64 x
  let uy := word64 y
  let ax := ux &&& 0x7fffffffffffffff#64
  let ay := uy &&& 0x7fffffffffffffff#64
  if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then dupE64 (ofW64 0x7ff8000000000000#64)
  else if decide ((0x7ff0000000000000#64).toNat < ay.toNat) then dupE64 (ofW64 0x7ff8000000000000#64)
  else if decide ((0x8000000000000000#64).toNat < ux.toNat) then dupE64 (ofW64 0x7ff8000000000000#64)
  else
    let yneg := decide ((0x7fffffffffffffff#64).toNat < uy.toNat)
    let yz := decide (ay.toNat < (1#64).toNat)
    if decide (ax.toNat < (1#64).toNat) then
      (if yz then dupE64 (ofW64 0x7ff8000000000000#64)
        else if yneg then dupE64 (ofW64 0x7ff0000000000000#64) else dupE64 (ofW64 0#64))
    else if decide (ax = 0x7ff0000000000000#64) then
      (if yz then dupE64 (ofW64 0x7ff8000000000000#64)
        else if yneg then dupE64 (ofW64 0#64) else dupE64 (ofW64 0x7ff0000000000000#64))
    else if yz then dupE64 (ofW64 0x3ff0000000000000#64)
    else if decide (ay.toNat < (0x7ff0000000000000#64).toNat) then
      (if decide (ax = 0x3ff0000000000000#64) then dupE64 (ofW64 0x3ff0000000000000#64)
        else magE64 (mag ax y) false)
    else if decide (ax = 0x3ff0000000000000#64) then dupE64 (ofW64 0x7ff8000000000000#64)
    else if decide ((if decide (ax.toNat < (0x3ff0000000000000#64).toNat) then 1#64 else 0#64) =
        (if yneg then 1#64 else 0#64)) then dupE64 (ofW64 0x7ff0000000000000#64)
    else dupE64 (ofW64 0#64)

/-! ## The shells' programs -/

/-- `pow_in`, in the context `[y, x]` of `Mathri.IR.Fn2DI`. -/
def powIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  -- ux: [y, x]; uy: [ux, y, x]; ax: [uy, ux, y, x]; ay: [ax, uy, ux, y, x]
  .note (.rem "pow_in: both ends of x^y. The special cases of pow first,") <|
  .note (.rem "each as a point interval") <|
  .let_ "ux" (.bits64 (v# 1))
  (.let_ "uy" (.bits64 (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  -- [ay, ax, uy, ux, y, x]
  (.note (.rem "pow(x, +-0) = 1 and pow(1, y) = 1, even for NaN") <|
   .ite (.ult (v# 0) (.word 1#64)) (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64)))
  (.ite (.eq (v# 3) (.word 0x3ff0000000000000#64)) (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64)))
  (.note (.rem "NaN arguments give NaN") <|
   .ite (.ult (.word 0x7ff0000000000000#64) (v# 1))
     (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64)))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64)))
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
          (dupIR64 (.ofBits64 (.or (.and (v# 7) (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64)))))
        (.ite (v# 1) (.flag .divByZero (v# 9) (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64))))
          (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64)))))
      (.ite (v# 0) (dupIR64 (v# 9)) (dupIR64 (.ofBits64 (.word 0#64)))))
  (.note (.rem "x = +-inf: 0 for y < 0, else infinity; negative for x < 0 and odd integer y") <|
   .ite (.eq (v# 5) (.word 0x7ff0000000000000#64))
    (.ite (.ite (v# 2) (v# 0) (v# 2))
      (.ite (v# 3) (dupIR64 (.ofBits64 (.word 0x8000000000000000#64)))
        (dupIR64 (.ofBits64 (.word 0xfff0000000000000#64))))
      (.ite (v# 3) (dupIR64 (.ofBits64 (.word 0#64))) (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64)))))
  (.note (.rem "\nFinite y: a negative x needs an integer y; the core gives |x|^y,") <|
   .note (.rem "negated for odd y") <|
   .ite (v# 1)
    (.ite (.ite (v# 2) (yNotIntDIR (v# 4)) (v# 2))
      (.flag .invalid (v# 9) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))
      (magIR64 (mag (v# 5) (v# 8)) (.ite (v# 3) (v# 1) (v# 3))))
  (.note (.rem "y = +-inf: 1 for |x| = 1, else +inf where (|x| < 1) agrees with (y < 0),") <|
   .note (.rem "else +0") <|
   .ite (.eq (v# 5) (.word 0x3ff0000000000000#64))
     (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64)))
  (.ite (.eq (.ite (.ult (v# 5) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
      (.ite (v# 3) (.word 1#64) (.word 0#64)))
    (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64))) (dupIR64 (.ofBits64 (.word 0#64)))))))))))))))))))

/-- `pown_in`, in the context `[n, x]`. -/
def pownIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64) :
    Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  -- ux: [n, x]; ax: [ux, n, x]
  .note (.rem "pown_in: both ends of x^n. The special cases of pown first,") <|
  .note (.rem "each as a point interval") <|
  .let_ "ux" (.bits64 (v# 1))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, n, x]
  (.note (.rem "pown(x, 0) = 1, even for NaN; else NaN stays") <|
   .ite (.eq (v# 2) (.word 0#64)) (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64)))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64)))
  -- nneg: [ax, ux, n, x]; odd: [nneg, …]; sx: [odd, nneg, …]
  (.note (.rem "nneg: n < 0. odd: n is odd. sx: the sign bit of x") <|
   .let_ "nneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "odd" (.eq (.and (v# 3) (.word 1#64)) (.word 1#64))
  (.let_ "sx" (.and (v# 3) (.word 0x8000000000000000#64))
  -- [sx, odd, nneg, ax, ux, n, x]
  (.note (.rem "\nx = +-0: infinity for n < 0, else 0; the sign of x for odd n") <|
   .ite (.ult (v# 3) (.word 1#64))
    (.ite (v# 2)
      (.flag .divByZero (v# 6)
        (.ite (v# 1) (dupIR64 (.ofBits64 (.or (v# 0) (.word 0x7ff0000000000000#64))))
          (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64)))))
      (.ite (v# 1) (dupIR64 (v# 6)) (dupIR64 (.ofBits64 (.word 0#64)))))
  (.note (.rem "x = +-inf: 0 for n < 0, else infinity; the sign of x for odd n") <|
   .ite (.eq (v# 3) (.word 0x7ff0000000000000#64))
    (.ite (v# 2)
      (.ite (v# 1) (dupIR64 (.ofBits64 (v# 0))) (dupIR64 (.ofBits64 (.word 0#64))))
      (.ite (v# 1) (dupIR64 (v# 6)) (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64)))))
  (.note (.rem "Otherwise |x|^n from the core, negated (ends swapped) for x < 0 and odd n") <|
   magIR64 (mag (v# 3) (v# 5))
     (.ite (v# 2) (.eq (v# 1) (.word 0x8000000000000000#64)) (v# 2)))))))))))

/-- `powr_in`, in the context `[y, x]`. -/
def powrIRI (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "powr_in: both ends of exp(y log x), for x >= 0.") <|
  .note (.rem "Special cases are point intervals") <|
  .let_ "ux" (.bits64 (v# 1))
  (.let_ "uy" (.bits64 (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffffffffffff#64))
  -- [ay, ax, uy, ux, y, x]
  (.note (.rem "NaN arguments give NaN; x < 0 is invalid") <|
   .ite (.ult (.word 0x7ff0000000000000#64) (v# 1))
     (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64)))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64)))
  (.ite (.ult (.word 0x8000000000000000#64) (v# 3))
    (.flag .invalid (v# 5) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))
  -- yneg: [ay, ax, uy, ux, y, x]; yz: [yneg, …]
  (.note (.rem "yneg: sign of y. yz: y = +-0") <|
   .let_ "yneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "yz" (.ult (v# 1) (.word 1#64))
  -- [yz, yneg, ay, ax, uy, ux, y, x]
  (.note (.rem "\nx = +-0: invalid for y = 0, +inf for y < 0, else +0") <|
   .ite (.ult (v# 3) (.word 1#64))
    (.ite (v# 0) (.flag .invalid (v# 7) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))
      (.ite (v# 1)
        -- divide-by-zero for finite `y` only: `powr(±0, -∞) = +∞` raises nothing
        (.ite (.ult (v# 2) (.word 0x7ff0000000000000#64))
          (.flag .divByZero (v# 7) (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64))))
          (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64))))
        (dupIR64 (.ofBits64 (.word 0#64)))))
  (.note (.rem "x = +inf: invalid for y = 0, +0 for y < 0, else +inf") <|
   .ite (.eq (v# 3) (.word 0x7ff0000000000000#64))
    (.ite (v# 0) (.flag .invalid (v# 7) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))
      (.ite (v# 1) (dupIR64 (.ofBits64 (.word 0#64))) (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64)))))
  (.note (.rem "y = +-0: 1") <| .ite (v# 0) (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64)))
  (.note (.rem "Finite y: the core gives x^y") <| .ite (.ult (v# 2) (.word 0x7ff0000000000000#64))
    (.ite (.eq (v# 3) (.word 0x3ff0000000000000#64)) (dupIR64 (.ofBits64 (.word 0x3ff0000000000000#64)))
      (magIR64 (mag (v# 3) (v# 6)) (.bconst false)))
  (.note (.rem "\ny = +-inf: invalid for x = 1, else +inf or +0 by x < 1 and the sign of y") <|
   .ite (.eq (v# 3) (.word 0x3ff0000000000000#64))
    (.flag .invalid (v# 7) (dupIR64 (.ofBits64 (.word 0x7ff8000000000000#64))))
  (.ite (.eq (.ite (.ult (v# 3) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
      (.ite (v# 1) (.word 1#64) (.word 0#64)))
    (dupIR64 (.ofBits64 (.word 0x7ff0000000000000#64))) (dupIR64 (.ofBits64 (.word 0#64)))))))))))))))))

/-! ## The shells' programs compute the models -/

theorem powIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64}
    {magF : BitVec 64 → Binary64 → BitVec 64} (hm : PdMagOK mag magF) (x y : Binary64) :
    (powIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powGIW magF x y := by
  simp only [powIRI, dupIR64, Exp.evalP, Env.get, hm, magIR64_eval, yOddDIR_eval, yNotIntDIR_eval,
    ite_self]
  simp only [powGIW, dupE64, word64, ofW64]

theorem pownIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magF : BitVec 64 → BitVec 64 → BitVec 64} (hm : PnMagOK mag magF) (x : Binary64) (n : BitVec 64) :
    (pownIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownGIW magF x n := by
  simp only [pownIRI, dupIR64, Exp.evalP, Env.get, hm, magIR64_eval]
  rfl

theorem powrIRI_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64}
    {magF : BitVec 64 → Binary64 → BitVec 64} (hm : PdMagOK mag magF) (x y : Binary64) :
    (powrIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      powrGIW magF x y := by
  simp only [powrIRI, dupIR64, Exp.evalP, Env.get, hm, magIR64_eval, ite_self]
  rfl

end Mathri.Pow
