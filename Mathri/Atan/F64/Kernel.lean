/-
The binary64 `atan_p0`, `asin_p0` and `acos_p0` as Lean models (the `cr` fast paths,
`Mathri.Atan.F64.CR.Fast`, reuse their reductions), in binary64 arithmetic without
FMA. Double-doubles are pairs `(hi, lo)` of value `hi + lo`; products go through
`Mathri.NoFma.hi` (`a64Prod`, the steps of `Mathri.NoFma.nf_prod2`).

The core `K(qh, ql) ≈ arctan(qh + ql)` on `[0, 1]` returns `(H, L)`:

    qh < 2^-4·(1 + 2^-7):   S = qh·qh,  H = qh,  L = ql + qh·(S·P(S))     P: Taylor to q^13
    otherwise:              t = qh rounded to 7 significant bits, j its index
                            h = ((qh - t) + ql)/(1 + qh·t),  S = h·h
                            H = Th[j],  L = Tl[j] + (h + h·(S·(C3 + S·(C5 + S·C7))))

with `Th[j] + Tl[j] ≈ arctan t`. The table has 256 entries: `t` runs over `2^-4·(1 + k/64)`,
`k = 1 … 192`, and `1`, whose index `256` reads entry `0`; `t = 2^-4` is never formed, since the
Taylor branch takes those `qh`.

The functions reduce to `K` on `1/a`, `a/√(1 - a²)` or `√(1 - a²)/a` as double-doubles, and
subtract the result from `π/2` or `π` (or add it to `π/2`) with one exact Fast2Sum.
-/
import Mathri.F64.Split

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats

/-- The words of an instance: the odd Taylor coefficients `C3 … C13` of `arctan` and the
tables `Th`, `Tl` of `arctan t`. -/
structure A64Words where
  wC3 : Nat
  wC5 : Nat
  wC7 : Nat
  wC9 : Nat
  wC11 : Nat
  wC13 : Nat
  Th : List (BitVec 64)
  Tl : List (BitVec 64)

/-- The binary64 value of a word. -/
abbrev d64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- The word of a binary64 value. -/
abbrev bits64 (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- `1`. -/
def wOne64 : Nat := 0x3ff0000000000000

/-- `0`. -/
def wZero64 : Nat := 0

/-- `RN(π/2)` and the rest `RN(π/2 - RN(π/2))`. -/
def wPI2h : Nat := 0x3ff921fb54442d18
def wPI2l : Nat := 0x3c91a62633145c07

/-- `RN(π)` and the rest `RN(π - RN(π))`. -/
def wPIh : Nat := 0x400921fb54442d18
def wPIl : Nat := 0x3ca1a62633145c07

/-- The word of `2^-4·(1 + 2^-7)`: below it, the Taylor branch. -/
def wTay : Nat := 0x3fb0200000000000

/-- The word of `2^-4`, the origin of the table's index. -/
def wT0 : Nat := 0x3fb0000000000000

/-- The table entry at index `j` (modulo the length, as the IR's tables). -/
def a64Tab (T : List (BitVec 64)) (j : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((j.setWidth 32).toNat % T.length) 0).toNat

/-! ## Exact and double-double steps -/

/-- The product without FMA: `(p, e)` with `p + e ≈ a·b` (`Mathri.NoFma.nf_prod2`). -/
def a64Prod (a b : Binary64) : Binary64 × Binary64 :=
  (NoFma.hi a 27 * NoFma.hi b 26, NoFma.hi a 27 * (b - NoFma.hi b 26) + (a - NoFma.hi a 27) * b)

/-- The product `(p, e)`, `p + e ≈ a·b`: with FMA (`fm`) `p = RN(a·b)` and `e = RN(a·b - p)`
(exact in the reductions), without it `a64Prod`. -/
def a64ProdF (fm : Bool) (a b : Binary64) : Binary64 × Binary64 :=
  if fm then (a * b, ExecFloat.Binary.fma a b (-(a * b))) else a64Prod a b

/-- Fast2Sum: `(s, e)` with `s + e = a + b` when `|a| ≥ |b|`. -/
def a64F2S (a b : Binary64) : Binary64 × Binary64 :=
  (a + b, b - ((a + b) - a))

/-- `(sh + sl)/a`. -/
def a64DivS (fm : Bool) (sh sl a : Binary64) : Binary64 × Binary64 :=
  let qh := sh / a
  let pe := a64ProdF fm qh a
  (qh, (((sh - pe.1) - pe.2) + sl) / a)

/-- `a/(sh + sl)`. -/
def a64DivA (fm : Bool) (a sh sl : Binary64) : Binary64 × Binary64 :=
  let qh := a / sh
  let pe := a64ProdF fm qh sh
  (qh, (((a - pe.1) - pe.2) - qh * sl) / sh)

/-- `√(wh + wl)`. -/
def a64Sqrt (fm : Bool) (wh wl : Binary64) : Binary64 × Binary64 :=
  let sh := ExecFloat.Binary.sqrt wh
  let pe := a64ProdF fm sh sh
  (sh, (((wh - pe.1) - pe.2) + wl) / (sh + sh))

/-- `1 - a²`, for `a < 1/√2`. -/
def a64WLo (fm : Bool) (a : Binary64) : Binary64 × Binary64 :=
  let pe := a64ProdF fm a a
  let v := d64 wOne64 - pe.1
  a64F2S v (((d64 wOne64 - v) - pe.1) - pe.2)

/-- `(1 - a)(1 + a)`, for `a ≥ 1/√2`. -/
def a64WHi (fm : Bool) (a : Binary64) : Binary64 × Binary64 :=
  let d := d64 wOne64 - a
  let u := d64 wOne64 + a
  let pe := a64ProdF fm d u
  a64F2S pe.1 (pe.2 + d * (a - (u - d64 wOne64)))

/-! ## The core -/

/-- The Taylor branch: `(qh, ql + qh·(S·P(S)))`. -/
def a64KerT (W : A64Words) (qh ql : Binary64) : Binary64 × Binary64 :=
  let S := qh * qh
  (qh, ql + qh * (S * (d64 W.wC3 + S * (d64 W.wC5 + S * (d64 W.wC7 + S * (d64 W.wC9 +
    S * (d64 W.wC11 + S * d64 W.wC13)))))))

/-- `t`'s word: `qh`'s rounded to 7 significant bits. -/
def a64TW (qh : Binary64) : BitVec 64 :=
  (bits64 qh + 0x200000000000#64) &&& 0xffffc00000000000#64

/-- The table branch on `t`'s word `tw`. -/
def a64KerB (W : A64Words) (qh ql : Binary64) (tw : BitVec 64) : Binary64 × Binary64 :=
  let t := d64 tw.toNat
  let j := (tw - BitVec.ofNat 64 wT0) >>> 46
  let h := ((qh - t) + ql) / (d64 wOne64 + qh * t)
  let S := h * h
  (a64Tab W.Th j, a64Tab W.Tl j + (h + h * (S * (d64 W.wC3 + S * (d64 W.wC5 + S * d64 W.wC7)))))

/-- **The core** `K(qh, ql) = (H, L)`, `H + L ≈ arctan(qh + ql)`. -/
def a64Ker (W : A64Words) (qh ql : Binary64) : Binary64 × Binary64 :=
  if (bits64 qh).toNat < wTay then a64KerT W qh ql else a64KerB W qh ql (a64TW qh)

/-- `(Ch + Cl) - (H + L)`, rounded once at the end. -/
def a64CombSub (ch cl : Binary64) (k : Binary64 × Binary64) : Binary64 :=
  let s := ch - k.1
  s + (((ch - s) - k.1) + (cl - k.2))

/-- `(Ch + Cl) + (H + L)`, rounded once at the end. -/
def a64CombAdd (ch cl : Binary64) (k : Binary64 × Binary64) : Binary64 :=
  let s := ch + k.1
  s + (((ch - s) + k.1) + (cl + k.2))

/-- `H + L`. -/
def a64Sum (k : Binary64 × Binary64) : Binary64 := k.1 + k.2

/-! ## The functions on `a = |x|` -/

/-- `arctan a` for `2^-27 ≤ a < 2^54`. -/
def a64AtanK (fm : Bool) (W : A64Words) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < wOne64 + 1 then a64Sum (a64Ker W a (d64 wZero64))
  else
    let q := a64DivS fm (d64 wOne64) (d64 wZero64) a
    a64CombSub (d64 wPI2h) (d64 wPI2l) (a64Ker W q.1 q.2)

/-- `K(a/√(1 - a²))`, for `a < 1/√2`. -/
def a64KLo (fm : Bool) (W : A64Words) (a : Binary64) : Binary64 × Binary64 :=
  let w := a64WLo fm a
  let s := a64Sqrt fm w.1 w.2
  let q := a64DivA fm a s.1 s.2
  a64Ker W q.1 q.2

/-- `K(√(1 - a²)/a)`, for `1/√2 ≤ a < 1`. -/
def a64KHi (fm : Bool) (W : A64Words) (a : Binary64) : Binary64 × Binary64 :=
  let w := a64WHi fm a
  let s := a64Sqrt fm w.1 w.2
  let q := a64DivS fm s.1 s.2 a
  a64Ker W q.1 q.2

/-- The word of `RN(1/√2)`, above `1/√2`: `a` below it is below `1/√2`. -/
def wISq2 : Nat := 0x3fe6a09e667f3bcd

/-- `arcsin a` for `2^-26 ≤ a < 1`. -/
def a64AsinK (fm : Bool) (W : A64Words) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < wISq2 then a64Sum (a64KLo fm W a)
  else a64CombSub (d64 wPI2h) (d64 wPI2l) (a64KHi fm W a)

/-- `arccos x` for `2^-55 ≤ |x| < 1`, `a = |x|`, `neg` the sign of `x`. -/
def a64AcosK (fm : Bool) (W : A64Words) (a : Binary64) (neg : Bool) : Binary64 :=
  if (bits64 a).toNat < wISq2 then
    if neg then a64CombAdd (d64 wPI2h) (d64 wPI2l) (a64KLo fm W a)
    else a64CombSub (d64 wPI2h) (d64 wPI2l) (a64KLo fm W a)
  else
    if neg then a64CombSub (d64 wPIh) (d64 wPIl) (a64KHi fm W a)
    else a64Sum (a64KHi fm W a)

/-! ## The whole functions -/

/-- The quiet NaN returned off the domain. -/
def wNaN64 : Nat := 0x7ff8000000000000

/-- The sign bit. -/
def wSgn64 : BitVec 64 := 0x8000000000000000#64

/-- `|x|`'s word. -/
abbrev absW (x : Binary64) : BitVec 64 := bits64 x &&& 0x7fffffffffffffff#64

/-- `r` with the sign of `x` flipped in: `r`'s word XOR `x`'s sign bit. -/
def a64Sgn (r x : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (bits64 r ^^^ (bits64 x &&& wSgn64)).toNat

/-- `atan`. -/
def atan64F (fm : Bool) (W : A64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then x
      else a64Sgn (a64AtanK fm W (d64 (absW x).toNat)) x
    else a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `asin`. -/
def asin64F (fm : Bool) (W : A64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then x
    else a64Sgn (a64AsinK fm W (d64 (absW x).toNat)) x
  else if (absW x).toNat < wOne64 + 1 then a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `acos`. -/
def acos64F (fm : Bool) (W : A64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then d64 wPI2h
    else a64AcosK fm W (d64 (absW x).toNat) (!decide ((bits64 x).toNat < 2 ^ 63))
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then d64 wZero64 else d64 wPIh
  else d64 wNaN64

end Mathri.Atan
