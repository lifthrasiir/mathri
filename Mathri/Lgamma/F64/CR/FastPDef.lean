/-
The model of the fast path of the correctly rounded binary64 `lgamma` in round-to-nearest (`nf`: no
FMA), on the kernels of `Mathri.Lgamma.F64.CR.FastKer`; see `Mathri.Lgamma.F64.CR.Fast`.
-/
module

public import Mathri.Lgamma.F64.CR.FastKer
public import Mathri.Lgamma.F64.Data
public import Mathri.F64.EndsS

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

/-- `round(v)` for `|v| < 2^51` (`Mathri.Tgamma.rnd52`). -/
def rnd52 (v : Binary64) : Binary64 × Int :=
  let c := fw 0x4338000000000000
  let s := v + c
  (s - c, (ExecFloat.Binary.toNatBits s % 2 ^ 52 : Nat) - (2 ^ 51 : Int))

/-- `log Γ(1 + t)` from its cell, `|t| ≤ 1/2`. -/
def lgFCell (nf : Bool) (t : Binary64) : Binary64 × Binary64 :=
  let y := fw 0x4040000000000000 * t
  let k := rnd52 y
  cell4 nf (row17 lgC ((k.2 + 16) % 64).toNat) (y - k.1)

/-- A binary64 word times `2^-k` (the result normal; `0` stays). -/
def scaleW (w k : Nat) : Nat := if w % 2 ^ 63 = 0 then w else w - k * 2 ^ 52

/-- The words of `H` of a zero cell in the variable `v = u·2^e`: coefficient `j` times `2^(-je)`
(`[c0h, c0l, …, c3h, c3l, c4, …]`). The same values bit for bit as in `u`, and the coefficients
stay moderate (`c₁₂` of the cell near `-16` is above `2^500` in `u`). -/
def zfScale (e : Nat) (H : List Nat) : List Nat :=
  H.zipIdx.map fun p => scaleW p.1 ((if p.2 < 8 then p.2 / 2 else p.2 - 4) * e)

/-- `e` with `R·2^e` in `[1/4, 1/2)`, from the word of the radius `R`. -/
def zfExp (R : Nat) : Nat := 1021 - R / 2 ^ 52

/-- The words of `H` padded with zeros to the longest zero cell's length, so that every cell is the
same program. -/
def zfPad (H : List Nat) : List Nat := H ++ List.replicate (18 - H.length) 0

/-- The zero cell `z` at `x` (`|x - c| ≤ R`): `a0 + u·H(u)`, `H` in the variable `u·2^e`. -/
def lgFZero (nf : Bool) (z : List Nat) (x : Binary64) : Binary64 × Binary64 :=
  let u := x - fw (z.getD 0 0)
  let e := zfExp (z.getD 3 0)
  let v := u * fw ((1023 + e) * 2 ^ 52)
  let H := cell4 nf (zfPad (zfScale e (z.drop 4))) v
  ddAdd (ddMulD nf H u) (fw (z.getD 1 0), fw (z.getD 2 0))

/-- The binary64 of a natural number below `2^52`. -/
def ofSmall (j : Nat) : Binary64 := fw (0x4330000000000000 + j) - fw 0x4330000000000000

/-- The slots of the chain for `n ≥ 3`: `j + 2` and the threshold `j + 5/2` (`n > j + 5/2`),
`j < 6`. -/
def lfPC : List ℕ := [0x4000000000000000, 0x4008000000000000, 0x4010000000000000,
  0x4014000000000000, 0x4018000000000000, 0x401c000000000000]
def lfPA : List ℕ := [0x4004000000000000, 0x400c000000000000, 0x4012000000000000,
  0x4016000000000000, 0x401a000000000000, 0x401e000000000000]

/-- The slots for `n ≤ 0`: `-j` and the threshold `-1/2 - j` (`n < -1/2 - j`), `j < 17`. -/
def lfNC : List ℕ := [0x0000000000000000, 0xbff0000000000000, 0xc000000000000000,
  0xc008000000000000, 0xc010000000000000, 0xc014000000000000, 0xc018000000000000,
  0xc01c000000000000, 0xc020000000000000, 0xc022000000000000, 0xc024000000000000,
  0xc026000000000000, 0xc028000000000000, 0xc02a000000000000, 0xc02c000000000000,
  0xc02e000000000000, 0xc030000000000000]
def lfNA : List ℕ := [0xbfe0000000000000, 0xbff8000000000000, 0xc004000000000000,
  0xc00c000000000000, 0xc012000000000000, 0xc016000000000000, 0xc01a000000000000,
  0xc01e000000000000, 0xc021000000000000, 0xc023000000000000, 0xc025000000000000,
  0xc027000000000000, 0xc029000000000000, 0xc02b000000000000, 0xc02d000000000000,
  0xc02f000000000000, 0xc030800000000000]

/-- The slot `j` for `n ≥ 3`: `x - (j + 2)` when `j + 2 < n`, else `1`. -/
noncomputable def lgSlotP (x r : Binary64) (j : ℕ) : Binary64 :=
  if decide (fw (lfPA.getD j 0) < r) then x - fw (lfPC.getD j 0) else fw 0x3ff0000000000000

/-- The slot `j` for `n ≤ 0`: `|x + j|` when `j < -n`, else `1`. -/
noncomputable def lgSlotN (x r : Binary64) (j : ℕ) : Binary64 :=
  ExecFloat.Binary.abs
    (if decide (r < fw (lfNA.getD j 0)) then x - fw (lfNC.getD j 0) else fw 0x3ff0000000000000)

/-- The product of the chain for `r = round(x) ≤ 0`, `t = x - r`: `|t|`, `|x|·|t|` in one step
and the chain from `r ≤ -2` on. -/
noncomputable def lgNegChain (nf : Bool) (x r t : Binary64) : Binary64 × Binary64 :=
  if decide (fw 0xbfe0000000000000 < r) then (ExecFloat.Binary.abs t, fw 0)
  else if decide (fw 0xbff8000000000000 < r) then
    Mathri.Tgamma.ddMD nf (ExecFloat.Binary.abs t) (fw 0) (ExecFloat.Binary.abs x)
  else Mathri.Tgamma.ddChain nf (ExecFloat.Binary.abs t, fw 0)
    ((List.range 17).map (lgSlotN x r))

/-- The middle path off the zero cells, `-17.5 < x < 8.5`. The chains have 6 and 17 slots
(`lgSlotP`, `lgSlotN`): a slot out of range multiplies by `1`. For `n = round(x)` from `-1` to `2`
there is at most one product (`lgNegChain`). -/
noncomputable def lgFastMid (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let n := rnd52 x
  let t := x - n.1
  let G := lgFCell nf t
  if decide (fw 0x3ff8000000000000 < n.1) then
    let P := if decide (fw 0x4004000000000000 < n.1) then
        Mathri.Tgamma.ddChain nf (x - fw 0x3ff0000000000000, fw 0)
          ((List.range 6).map (lgSlotP x n.1))
      else (x - fw 0x3ff0000000000000, fw 0)
    -- the chain does not renormalise: `lnDD` wants `|l| ≤ 2^-50·h`
    ddAdd G (lnDD nf (f2s P.1 P.2))
  else if decide (fw 0x3fe0000000000000 < n.1) then G
  else
    let D := lgNegChain nf x n.1 t
    ddAdd G (ddNeg (lnDD nf (f2s D.1 D.2)))

/-- `log |x|`, `0 < |x| < 2^-56`: `lnDD` takes a normal number, so a subnormal is scaled by `2^54`
first. -/
def lgFastLnAbs (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let a := ExecFloat.Binary.abs x
  if ExecFloat.Binary.toNatBits a < 0x0010000000000000 then
    let c := fw 0x4350000000000000
    ddAdd (lnDD nf (a * c, fw 0)) (ddNeg (lnDD nf (c, fw 0)))
  else lnDD nf (a, fw 0)

/-- The tiny path, `|x| < 2^-56`. -/
def lgFastTiny (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  ddAddD (ddNeg (lgFastLnAbs nf x)) (-(fcw 9 * x))

/-- Stirling's path for `2^52 ≤ x`: `x·(lnDD x - 1) - lnDD x/2 + log(2π)/2`, computed in units
of `2^520` (Dekker's product and `TwoSum` must not overflow near `lgammaTop`). The term `1/(12x)`
is below `2^-100` of the value. -/
def lgFastBig (nf : Bool) (x : Binary64) (lx : Binary64 × Binary64) : Binary64 × Binary64 :=
  let s : Binary64 := fw 0x1f70000000000000
  let S : Binary64 := fw 0x6070000000000000
  let h : Binary64 := fw 0x9f60000000000000
  let a := ddMulD nf (ddAddD lx (fw 0xbff0000000000000)) (x * s)
  let b := ddAdd (ddAdd a (lx.1 * h, lx.2 * h)) (fcw 7 * s, fcw 8 * s)
  (b.1 * S, b.2 * S)

/-- Stirling's path, `8.5 ≤ x`. -/
def lgFastStir (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let lx := lnDD nf (x, fw 0)
  if ExecFloat.Binary.toNatBits x < 0x4330000000000000 then stirDD nf x lx
  else lgFastBig nf x lx

/-- The reflection, `x ≤ -17.5` (`|x| < 2^52`, `x` no integer). `y = -x` is rounded to an integer by
adding and subtracting `2^52` (`rnd52` would be wrong for `2^51 < y`: `x + 1.5·2^52` has spacing
`1/2` there). -/
def lgFastRefl (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let y := -x
  let c := fw 0x4330000000000000
  let t := ((y + c) - c) - y
  let ly := lnDD nf (y, fw 0)
  let G := ddAdd (lgFCell nf t) (lgFCell nf (-t))
  let r := ddAdd G (ddNeg (lnDD nf (ExecFloat.Binary.abs t, fw 0)))
  ddAdd (ddAdd r (ddNeg ly)) (ddNeg (stirDD nf y ly))

/-- `2^-65`, `2^-72`. -/
def lgE : Binary64 := fw 0x3be0000000000000

def lgEZ : Binary64 := fw 0x3b70000000000000

/-- The width of the tests: `|h|·2^-65`. -/
def lgEW (h : Binary64) : Binary64 := ExecFloat.Binary.abs h * lgE

/-- The width in a zero cell of the constant `a`: `|h|·2^-65 + |a|·2^-72`. -/
def lgEWZ (h a : Binary64) : Binary64 :=
  ExecFloat.Binary.abs h * lgE + ExecFloat.Binary.abs a * lgEZ

/-- The guard of the tests: `|l| < |h|·2^-30` and `|h| > 2^-900`. -/
def lgOK (h l : Binary64) : Bool :=
  decide (ExecFloat.Binary.abs l < ExecFloat.Binary.abs h * fw 0x3e10000000000000) &&
    decide (fw 0x07b0000000000000 < ExecFloat.Binary.abs h)

/-- Ziv's test with the width `e`. -/
def lgZiv (h l e : Binary64) : Bool :=
  lgOK h l &&
    (ExecFloat.Binary.toNatBits (h + (l - e)) == ExecFloat.Binary.toNatBits (h + (l + e)))

/-- The test of the interval version (`Mathri.F64.f64_near`): the magnitude word of
`RN(RN(h - RN(h + l)) + l)` is above that of `e`. -/
def lgNear (h l e : Binary64) : Bool :=
  lgOK h l && decide (ExecFloat.Binary.toNatBits e % 2 ^ 63 <
    ExecFloat.Binary.toNatBits (h - (h + l) + l) % 2 ^ 63)

/-! ## The dispatch -/

/-- The zero cell's index of `x = n + t` (`s = x + 1.5·2^52`), `64` when past the table. -/
def lgZI (s : Binary64) (neg : Bool) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s) + BitVec.ofNat 32 (ExecFloat.Binary.toNatBits s) +
    (if neg then 35#32 else 34#32)

/-- The zero cell of `x`, `[]` when it has none. -/
def lgZCell (x : Binary64) : List Nat :=
  let s := x + fw 0x4338000000000000
  zf.getD (Mathri.Lgamma.F64.Data.ZI.getD
    ((lgZI s (decide (x < s - fw 0x4338000000000000))).toNat % 64) 30) []

/-- **The fast path** of a finite `x` that is no special value: `((h, l), e)`. -/
noncomputable def lgFastP (nf : Bool) (x : Binary64) : (Binary64 × Binary64) × Binary64 :=
  if decide (ExecFloat.Binary.abs x < fw 0x3c70000000000000) then
    let r := lgFastTiny nf x
    (r, lgEW r.1)
  else if decide (fw 0xc031800000000000 < x) then
    if decide (x < fw 0x4021000000000000) then
      let z := lgZCell x
      if decide (fw (z.getD 3 0) < ExecFloat.Binary.abs (x - fw (z.getD 0 0))) then
        let r := lgFastMid nf x
        (r, lgEW r.1)
      else
        let r := lgFZero nf z x
        (r, lgEWZ r.1 (fw (z.getD 1 0)))
    else
      let r := lgFastStir nf x
      (r, lgEW r.1)
  else
    let r := lgFastRefl nf x
    (r, lgEW r.1)

/-- **`_cr`'s fast path**: the sum of Ziv's test when it passes, else `a` (the accurate path). -/
noncomputable def lgCrM (nf : Bool) (x a : Binary64) : Binary64 :=
  let p := lgFastP nf x
  if lgZiv p.1.1 p.1.2 p.2 then p.1.1 + (p.1.2 - p.2) else a

/-- **`_in`'s fast path**: the ends from `RN(h + l)` and the sign of the rest when the test passes,
else `a`. -/
noncomputable def lgInM (nf : Bool) (x : Binary64) (a : Binary64 × Binary64) :
    Binary64 × Binary64 :=
  let p := lgFastP nf x
  if lgNear p.1.1 p.1.2 p.2 then
    Mathri.F64.endsSF (p.1.1 + p.1.2)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1.1 - (p.1.1 + p.1.2) + p.1.2)))
  else a

end Mathri.Lgamma
