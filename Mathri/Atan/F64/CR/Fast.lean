/-
The fast path of the correctly rounded binary64 `atan`, `asin` and `acos`, as Lean models in
binary64 arithmetic without FMA. It runs the reductions of the `p0` programs
(`Mathri.Atan.a64DivS`, `a64DivA`, `a64Sqrt`, `a64WLo`, `a64WHi`) and a core `K2(qh, ql) = (H, L)`
that keeps `arctan(qh + ql)` as a double-double:

    qh < 2^-8·(1 + 2^-7):   S = qh·qh,  H = qh,  L = ql + (qh·(S·P(S)) - S·ql)  P: Taylor to q^9
    otherwise:              t = qh rounded to 7 significant bits, j its index
                            D = 1 + qh·t + ql·t as (dh, dl), dh = RN(D)
                            h = (qh - t + ql)/D as (hh, hl)
                            c = hh·(S·(C3 + S·(C5 + … + S·C11))),  S = hh·hh
                            (H, e) = Fast2Sum(Th[j], hh),  L = e + (Tl[j] + (hl + c))

with `Th[j] + Tl[j] ≈ arctan t`. The table has 512 entries: `t` runs over `2^-8·(1 + k/64)`,
`k = 1 … 448`, and `1`, whose index `512` reads entry `0`.

The result is the double-double `(H, L)`, or `(Ch + Cl) ± (H + L)` as `(s, l)` with one exact
Fast2Sum (`a64Comb2Sub`, `a64Comb2Add`). Ziv's test (`Mathri.Sin.c64_ziv`) then compares
`RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·2^-63)`, by their words: when they differ,
the accurate path runs on the word of `x`.
-/
module

public import Mathri.Atan.F64.Kernel

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats

/-- The words of the fast path: the odd Taylor coefficients `C3 … C11` (as in the `p0` core) and
the tables `Th`, `Tl` of `arctan t`, 512 entries each. -/
structure A64CRWords where
  wC3 : Nat
  wC5 : Nat
  wC7 : Nat
  wC9 : Nat
  wC11 : Nat
  Th : List (BitVec 64)
  Tl : List (BitVec 64)

/-- The word of `2^-8·(1 + 2^-7)`: below it, the Taylor branch. -/
def wTay2 : Nat := 0x3f70200000000000

/-- The word of `2^-8`, the origin of the table's index. -/
def wT02 : Nat := 0x3f70000000000000

/-- The word of `2^-63`. -/
def wE63A : Nat := 0x3c00000000000000

/-! ## The core -/

/-- The Taylor branch: `(qh, ql + (qh·(S·P(S)) - S·ql))`, `P` to `q^9` (`-S·ql`: the slope of `arctan` at `qh`). -/
def a64K2T (W : A64CRWords) (qh ql : Binary64) : Binary64 × Binary64 :=
  let S := qh * qh
  (qh, ql + (qh * (S * (d64 W.wC3 + S * (d64 W.wC5 + S * (d64 W.wC7 + S * d64 W.wC9)))) - S * ql))

/-- `1 + qh·t + ql·t` as `(dh, dl)`. -/
def a64K2D (qh ql t : Binary64) : Binary64 × Binary64 :=
  let pe := a64Prod qh t
  let d0 := d64 wOne64 + pe.1
  let m := ((d64 wOne64 - d0) + pe.1) + pe.2
  let dh := d0 + m
  (dh, (m - (dh - d0)) + ql * t)

/-- `(n + ql)/(dh + dl)` as `(hh, hl)`. -/
def a64K2H (n ql dh dl : Binary64) : Binary64 × Binary64 :=
  let hh := (n + ql) / dh
  let pe := a64Prod hh dh
  (hh, ((((n - pe.1) - pe.2) + ql) - hh * dl) / dh)

/-- The table branch on `t`'s word `tw`. -/
def a64K2B (W : A64CRWords) (qh ql : Binary64) (tw : BitVec 64) : Binary64 × Binary64 :=
  let t := d64 tw.toNat
  let j := (tw - BitVec.ofNat 64 wT02) >>> 46
  let d := a64K2D qh ql t
  let h := a64K2H (qh - t) ql d.1 d.2
  let S := h.1 * h.1
  let c := h.1 * (S * (d64 W.wC3 + S * (d64 W.wC5 + S * (d64 W.wC7 + S * (d64 W.wC9 +
    S * d64 W.wC11)))))
  let s := a64F2S (a64Tab W.Th j) h.1
  (s.1, s.2 + (a64Tab W.Tl j + (h.2 + c)))

/-- **The core** `K2(qh, ql) = (H, L)`, `H + L ≈ arctan(qh + ql)`. -/
def a64K2 (W : A64CRWords) (qh ql : Binary64) : Binary64 × Binary64 :=
  if (bits64 qh).toNat < wTay2 then a64K2T W qh ql else a64K2B W qh ql (a64TW qh)

/-- `(Ch + Cl) - (H + L)` as `(s, l)`. -/
def a64Comb2Sub (ch cl : Binary64) (k : Binary64 × Binary64) : Binary64 × Binary64 :=
  let s := ch - k.1
  (s, ((ch - s) - k.1) + (cl - k.2))

/-- `(Ch + Cl) + (H + L)` as `(s, l)`. -/
def a64Comb2Add (ch cl : Binary64) (k : Binary64 × Binary64) : Binary64 × Binary64 :=
  let s := ch + k.1
  (s, ((ch - s) + k.1) + (cl + k.2))

/-! ## The functions on `a = |x|`, as double-doubles -/

/-- `arctan a` for `2^-27 ≤ a < 2^54`. -/
def a64AtanF (fm : Bool) (W : A64CRWords) (a : Binary64) : Binary64 × Binary64 :=
  if (bits64 a).toNat < wOne64 + 1 then a64K2 W a (d64 wZero64)
  else
    let q := a64DivS fm (d64 wOne64) (d64 wZero64) a
    a64Comb2Sub (d64 wPI2h) (d64 wPI2l) (a64K2 W q.1 q.2)

/-- `K2(a/√(1 - a²))`, for `a < 1/√2`. -/
def a64K2Lo (fm : Bool) (W : A64CRWords) (a : Binary64) : Binary64 × Binary64 :=
  let w := a64WLo fm a
  let s := a64Sqrt fm w.1 w.2
  let q := a64DivA fm a s.1 s.2
  a64K2 W q.1 q.2

/-- `K2(√(1 - a²)/a)`, for `1/√2 ≤ a < 1`. -/
def a64K2Hi (fm : Bool) (W : A64CRWords) (a : Binary64) : Binary64 × Binary64 :=
  let w := a64WHi fm a
  let s := a64Sqrt fm w.1 w.2
  let q := a64DivS fm s.1 s.2 a
  a64K2 W q.1 q.2

/-- `arcsin a` for `2^-26 ≤ a < 1`. -/
def a64AsinF (fm : Bool) (W : A64CRWords) (a : Binary64) : Binary64 × Binary64 :=
  if (bits64 a).toNat < wISq2 then a64K2Lo fm W a
  else a64Comb2Sub (d64 wPI2h) (d64 wPI2l) (a64K2Hi fm W a)

/-- `arccos x` for `2^-55 ≤ |x| < 1`, from `a = |x|` and the sign `neg` of `x`. -/
def a64AcosF (fm : Bool) (W : A64CRWords) (a : Binary64) (neg : Bool) : Binary64 × Binary64 :=
  if (bits64 a).toNat < wISq2 then
    if neg then a64Comb2Add (d64 wPI2h) (d64 wPI2l) (a64K2Lo fm W a)
    else a64Comb2Sub (d64 wPI2h) (d64 wPI2l) (a64K2Lo fm W a)
  else
    if neg then a64Comb2Sub (d64 wPIh) (d64 wPIl) (a64K2Hi fm W a)
    else a64K2Hi fm W a

/-! ## Ziv's test and the whole functions -/

/-- `RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·2^-63)`. -/
def a64Ziv (k : Binary64 × Binary64) : Binary64 × Binary64 :=
  (k.1 + (k.2 - k.1 * d64 wE63A), k.1 + (k.2 + k.1 * d64 wE63A))

/-- The answer of the fast path on `x` from `k` when Ziv's test passes (with the sign of `x`
flipped in for `sgn`), else the accurate path `acc` on `x`'s word. -/
def a64Sel (k : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) (sgn : Bool) :
    Binary64 :=
  if 0 < (bits64 (a64Ziv k).1 ^^^ bits64 (a64Ziv k).2).toNat then acc (bits64 x)
  else if sgn then a64Sgn (a64Ziv k).1 x else (a64Ziv k).1

/-- `atan` `cr`, around the accurate path `acc`. -/
def atan64CRF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then x
      else a64Sel (a64AtanF fm W (d64 (absW x).toNat)) acc x true
    else a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `asin` `cr`. -/
def asin64CRF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then x
    else a64Sel (a64AsinF fm W (d64 (absW x).toNat)) acc x true
  else if (absW x).toNat < wOne64 + 1 then a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `acos` `cr`. -/
def acos64CRF (fm : Bool) (W : A64CRWords) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then d64 wPI2h
    else a64Sel (a64AcosF fm W (d64 (absW x).toNat) (!decide ((bits64 x).toNat < 2 ^ 63))) acc x false
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then d64 wZero64 else d64 wPIh
  else d64 wNaN64

end Mathri.Atan
