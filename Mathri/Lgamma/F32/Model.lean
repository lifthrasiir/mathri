/-
The Lean model of the binary32 `lgamma` in the rounding mode `m` (docs/lgamma.md; its MathriIR
program is in `Mathri/Lgamma/F32/Fn.lean`). The binary64 to round, on `z = (double)x`
(`coreM`):

    -42.5 ≤ x < 0x1.18522p5     log |y|, y the kernel of `tgammaf`        (`lkerM`)
    0x1.18522p5 ≤ x < x₀        Stirling's series                          (`stirM`)
    x ≥ x₀ = 0x1.895f1cp121     2^200 (overflow, `Mathri.Lgamma.lgam_ovf`)
    x < -42.5                   the reflection                             (`reflM`)

and around it (`endsF`): `+∞` at `±0` and the negative integers (divide-by-zero), `+0` at `1` and
`2`, `+∞` at `±∞`, NaN at NaN.

`mathri_lgammaf_cr` (`lgCRF`) rounds `coreM` (or an exception's binary64) in the mode `m`;
`mathri_lgammaf_p0` (`lgP0F`) rounds the computed paths on the words (`Mathri.F32.rndBF`),
and has exceptions of its own near the zeros of `log |Γ|`.
-/
module

public import Mathri.Lgamma.F32.Refl
public import Mathri.Tgamma.F32.Model
public import Mathri.F32.CellPoly
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
open Mathri.Tgamma (TgWords ofW negInt)

/-- The word of `x₀ = 0x1.895f1cp121`, the least `x` with `log Γ(x)` above the overflow
threshold. -/
def wX0 : Nat := 0x7c44af8e

/-- `2^128 - 2^102`, returned at `x₀` itself: `log Γ(x₀) ≈ (1 - 1.5·2^-26)·2^128` lies between the
round-to-nearest overflow threshold and `2^128`, so downward and toward zero give the largest
binary32 without overflow. `2^128 - 2^102` rounds the same way in every mode and raises overflow
only where `log Γ(x₀)` does; `2^200` would raise it in every mode. -/
def wTop : Nat := 0x47effffff8000000

/-- The finite nonzero non-pole inputs other than `1` and `2`: the binary64 to round. -/
noncomputable def coreM (m : Mode) (W : CPWords) (TW : TgWords) (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  let z := extM m (ofW ux)
  if ux.toNat < (0x80000000#32).toNat then
    (if ax.toNat < (BitVec.ofNat 32 Tgamma.wXHI).toNat then lkerM m W TW ax z
     else if ax.toNat < (BitVec.ofNat 32 wX0).toNat then stirM m W z
     else if ax = BitVec.ofNat 32 wX0 then f64w wTop else f64w Tgamma.wHuge)
  else if (BitVec.ofNat 32 Tgamma.wNeg).toNat < ax.toNat then reflM m W TW z
  else lkerM m W TW ax z

/-- Whether `coreM` is the overflow's constant (`x ≥ x₀`). -/
def isOvf (ux : BitVec 32) : Bool :=
  if ux.toNat < (0x80000000#32).toNat then
    (if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wX0).toNat then false else true)
  else false

/-- The specials, around the result `r` of the other inputs. -/
noncomputable def endsF (ux : BitVec 32) (r : Binary32) : Binary32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32) = 0#32 then ofW 0x7f800000#32
    else if negInt ux = true then ofW 0x7f800000#32
    else if ux = 0x3f800000#32 then ofW 0#32
    else if ux = 0x40000000#32 then ofW 0#32
    else r
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then ofW 0x7f800000#32 else ofW 0x7fc00000#32

/-- The model of `mathri_lgammaf_cr` in the mode `m`. -/
noncomputable def lgCRF (m : Mode) (W : CPWords) (TW : TgWords) (X : List (Nat × Nat))
    (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  cpExc m X ux (endsF ux (rndM m (coreM m W TW ux)))

/-- The model of `mathri_lgammaf_p0` in the mode `m`. -/
noncomputable def lgP0F (m : Mode) (W : CPWords) (TW : TgWords) (X : List (Nat × Nat))
    (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  cpExc m X ux (endsF ux
    (if isOvf ux then rndM m (coreM m W TW ux) else F32.rndBF m (coreM m W TW ux)))

end Mathri.Lgamma
