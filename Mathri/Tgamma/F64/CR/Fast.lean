/-
The fast path of the correctly rounded binary64 `tgamma`, as a Lean model in round-to-nearest
(`nf`: no FMA), on the kernels of `Mathri.Lgamma.F64.CR.FastKer`:

    2^-106 ≤ |x| < 8.5:  n = round(x), t = x - n, k = round(32t), z = 32t - k   (exact)
                         G = cell k at z ≈ Γ(1 + t) (`tgC`, 2^-73.5),
                         n ≥ 1: G·(x - 1)…(x - n + 1);  n ≤ 0: G/(t·x·(x + 1)…(x - n - 1))
                         (p0's `Mathri.Tgamma.ddChain`, short for `-1 ≤ n ≤ 2`; `ddDivR`)
    8.5 ≤ x < tgammaTop: e^L, L = stirDD(x, lnDD x)
    -184 < x ≤ -8.5:     e^L, L = log(G(t)·G(-t)/(|t|·y)) - stirDD(y, lnDD y), y = -x
                         (sign: negative iff ⌊x⌋ is odd)

The value is `2^ie·(h + l)` with `ie = 0` on the first path. Ziv's test (`tgZiv`) with the width
`e = |h|·2^-65` decides `RN(|Γ(x)|)`; `_in` takes `Mathri.Erf.erf_near`'s test with the same width.
A result outside the normal range (`ie` with `|h|·2^ie ≥ 2^1023` or `< 2^-1022`) goes to the
accurate path, as does a failed test. The bounds (`2^-66`) are `tgFastMid_spec` (`FastMid`),
`tgFastStir_spec` (`FastLarge`), `tgFastRefl_spec` (`FastRefl`, `x > -177`; below that the result
is not normal) and, for the test, `tgZiv_spec` (`FastZiv`). Measured on a C prototype (3·10^5
random inputs): `2^-72.6` (middle), `2^-69.5` (Stirling), `2^-69.1` (reflection); `0.03 %` fail at
`2^-65`.
-/
module

public import Mathri.Lgamma.F64.CR.FastKer
public import Mathri.Tgamma.F64.CR.FastDivR
public import Mathri.Tgamma.F64.CR.TMD
public import Mathri.Tgamma.F64.MidFn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Lgamma (fw cell4 ddMul ddAdd ddNeg lnDD expDD stirDD)

/-- `1.5·2^52`. -/
def c52 : Binary64 := fw 0x4338000000000000

/-- The binary64 of a natural number below `2^52`: `(2^52 + j) - 2^52`, exact. -/
def ofSmall (j : Nat) : Binary64 := fw (0x4330000000000000 + j) - fw 0x4330000000000000

/-- `round(v)` for `|v| < 2^51`, as a binary64 and as an integer (from the word of
`v + 1.5·2^52`). -/
def rnd52 (v : Binary64) : Binary64 × Int :=
  let s := v + c52
  (s - c52, (ExecFloat.Binary.toNatBits s % 2 ^ 52 : Nat) - (2 ^ 51 : Int))

/-- `Γ(1 + t)` from its cell, `|t| ≤ 1/2`. -/
def tgFCell (nf : Bool) (t : Binary64) : Binary64 × Binary64 :=
  let y := fw 0x4040000000000000 * t
  let k := rnd52 y
  cell4 nf (Mathri.Lgamma.row17 Mathri.Lgamma.F64.CR.FastData.tgC ((k.2 + 16) % 64).toNat)
    (y - k.1)

/-- The middle path, `|x| < 8.5`: `(h, l)` near `Γ(x)` (signed). For `n = round(x)` of small
magnitude the factors are at most one (`n = 1`: the cell is the result; `n = 2`: one `ddMD`;
`n = 0, -1`: the divisor `x`, `x(x + 1)`), beyond that p0's chain of 8 slots (`tgFac`: a slot out
of range multiplies by `1`). For `n ≥ 3` the chain starts from `1`, independent of the cell. -/
noncomputable def tgFastMid (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let n := rnd52 x
  let t := x - n.1
  let G := tgFCell nf t
  if f64w wHalf64 < n.1 then
    if f64w (facPA.getD 1 0) < n.1 then
      ddMul nf G (ddChain nf (f64w wOne64, fw 0) ((List.range 8).map (tgFac true x n.1)))
    else if f64w (facPA.getD 0 0) < n.1 then ddMD nf G.1 G.2 (x - f64w (facPC.getD 0 0))
    else G
  else
    let D :=
      if n.1 < f64w (facNA.getD 1 0) then
        ddChain nf (t, fw 0) ((List.range 8).map (tgFac false x n.1))
      else if n.1 < f64w (facNA.getD 0 0) then ddMD nf t (fw 0) x
      else (t, fw 0)
    ddDivR nf G.1 G.2 D.1 D.2

/-- Stirling's path, `8.5 ≤ x`: `((h, l), ie)`, `Γ(x) ≈ 2^ie·(h + l)`. -/
def tgFastStir (nf : Bool) (x : Binary64) : (Binary64 × Binary64) × Int :=
  expDD nf (stirDD nf x (lnDD nf (x, fw 0)))

/-- The reflection, `x ≤ -8.5`: `|Γ(x)| ≈ 2^ie·(h + l)`. -/
noncomputable def tgFastRefl (nf : Bool) (x : Binary64) : (Binary64 × Binary64) × Int :=
  let n := rnd52 x
  let t := x - n.1
  let y := -x
  let at_ := ExecFloat.Binary.abs t
  let Q0 := ddMul nf (tgFCell nf t) (tgFCell nf (-t))
  let Q := ddDiv nf Q0.1 Q0.2 (at_ * y) (pdTP nf at_ y (at_ * y))
  expDD nf (ddAdd (lnDD nf Q) (ddNeg (stirDD nf y (lnDD nf (y, fw 0)))))

/-- `2^-65`. -/
def tgE : Binary64 := fw 0x3be0000000000000

/-- Ziv's test in round-to-nearest: `h + (l - e) = h + (l + e)`, `e = |h|·2^-65`. -/
def tgZiv (h l : Binary64) : Bool :=
  let e := ExecFloat.Binary.abs h * tgE
  ExecFloat.Binary.toNatBits (h + (l - e)) == ExecFloat.Binary.toNatBits (h + (l + e))

end Mathri.Tgamma
