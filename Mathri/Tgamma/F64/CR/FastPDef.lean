/-
The dispatch of the fast path of the correctly rounded binary64 `tgamma` over `tgFastMid`,
`tgFastStir` and `tgFastRefl` (`Mathri.Tgamma.F64.CR.Fast`), and what `_cr` and `_in` do with it.

The fast path gives `(h, l)`, the word `ie` of a power of two and the word `sg` of a sign:
`Γ(x) ≈ ±2^ie·(h + l)`. It does not cover `|x| < 2^-106` and `x ≤ -177` (`tgSkip`), which go
straight to the accurate path, as do results with `ie` outside `[-1021, 1021]`.
-/
module

public import Mathri.Tgamma.F64.CR.Fast
public import Mathri.Tgamma.F64.Fn
public import Mathri.F64.EndsS

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Lgamma FloatLib.Floats

/-- **The fast path**: `(h, l)`, the exponent `ie` and the sign word. -/
noncomputable def tgFastP (nf : Bool) (x : Binary64) :
    (Binary64 × Binary64) × BitVec 64 × BitVec 64 :=
  if decide (fw 0xc021000000000000 < x) then
    if decide (x < fw 0x4021000000000000) then (tgFastMid nf x, 0#64, 0#64)
    else
      let r := tgFastStir nf x
      (r.1, BitVec.ofInt 64 r.2, 0#64)
  else
    let r := tgFastRefl nf x
    (r.1, BitVec.ofInt 64 r.2, tgSign x)

/-- The arguments the fast path does not cover: `|x| < 2^-106` and `x ≤ -177`. -/
def tgSkip (x : Binary64) : Bool :=
  decide (ExecFloat.Binary.abs x < fw 0x3950000000000000) || !decide (fw 0xc066200000000000 < x)

/-- `-1021 ≤ ie ≤ 1021`: `2^ie·r` is normal for `r ∈ [0.98, 2.02]`. -/
def tgRange (ie : BitVec 64) : Bool := (ie + 1021#64).ult 2043#64

/-- `±2^ie·r`: `ie` added to the exponent of `r`, the sign word applied. -/
def tgScale (r : Binary64) (ie sg : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) + ie <<< 52) ^^^ sg).toNat)

/-- **`_cr`'s fast path**: the scaled sum when the range test and Ziv's test pass, else `a` (the
accurate path). -/
noncomputable def tgCrM (nf : Bool) (x a : Binary64) : Binary64 :=
  if tgSkip x then a else
    let p := tgFastP nf x
    if tgRange p.2.1 && tgZiv p.1.1 p.1.2 then tgScale (p.1.1 + p.1.2) p.2.1 p.2.2 else a

/-- The test of the interval version (`Mathri.Erf.erf_near`) with the width `|h|·2^-65`: the
magnitude word of `RN(RN(h - RN(h + l)) + l)` is above that of the width. -/
def tgNear (h l : Binary64) : Bool :=
  decide (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs h * tgE) % 2 ^ 63 <
    ExecFloat.Binary.toNatBits (h - (h + l) + l) % 2 ^ 63)

/-- **`_in`'s fast path**: the ends around `RN(h + l)`, scaled, and swapped for a negative sign,
when the tests pass, else `a`. -/
noncomputable def tgInM (nf : Bool) (x : Binary64) (a : Binary64 × Binary64) :
    Binary64 × Binary64 :=
  if tgSkip x then a else
    let p := tgFastP nf x
    if tgRange p.2.1 && tgNear p.1.1 p.1.2 then
      let c := Mathri.F64.endsSF (p.1.1 + p.1.2)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1.1 - (p.1.1 + p.1.2) + p.1.2)))
      let lo := tgScale c.1 p.2.1 p.2.2
      let hi := tgScale c.2 p.2.1 p.2.2
      if p.2.2 == 0#64 then (lo, hi) else (hi, lo)
    else a

end Mathri.Tgamma
