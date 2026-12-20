/-
The binary64 `lgamma` for `|x| ≥ 184`, as a Lean model: Stirling's series in the natural logarithm,

    Φ = (y + σ/2)·log y - y + log(2π)/2 + 1/(12y) - 1/(360y³) + E,

`σ = -1`, `E = 0` for `log Γ(y)` (`y = x ≥ 184`) and `σ = 1`, `E ≈ log|t| - log(Γ(1+t)Γ(1-t))`
for `-log|Γ(-y)|` (`y = -x`, the reflection). The terms are scaled by `P = 2^-520` from `y > 2^500` on
(`P = 1` below), so that every product stays in range up to `y = 2^1015`:

    (Lh, Ll) = log y (`lnK`),  D = Lh - 1  (exact),  s = y·P,  ph = s·D,  pl = TwoProduct error
    a = s + σP/2,  q = 1/y,  c = q·(A12 - q²·A360),  m = (C0 + c) + σ·Lh/2
    z = ph + ((pl + (a·Ll + m·P)) + E·P)                                     ≈ P·Φ

and the result is `z·Q`, `Q = 1/P` (`lgBig`), `+∞` with overflow past the largest binary64.
-/
module

public import Mathri.Lgamma.F64.LnK
public import Mathri.Tgamma.F64.Red

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP)
open Mathri.Log2 (L64Words)
open Mathri.Tgamma (wHalf64)

/-- `2^500`, `2^-520`, `2^520`, `-1/2`, `log(2π)/2`, `1/12`, `1/360` (rounded to nearest). -/
def wP500 : Nat := 0x5f30000000000000
def wM520 : Nat := 0x1f70000000000000
def wP520 : Nat := 0x6070000000000000
def wMHalf : Nat := 0xbfe0000000000000
def wBgC0 : Nat := 0x3fed67f1c864beb4
def wA12 : Nat := 0x3fb5555555555555
def wA360 : Nat := 0x3f66c16c16c16c17

/-- Past `2^500`. -/
def bgBig (y : Binary64) : Bool := decide (f64w wP500 < y)

/-- `P` and `Q = 1/P`. -/
def bgP (y : Binary64) : Binary64 := if bgBig y then f64w wM520 else f64w wOne64
def bgQ (y : Binary64) : Binary64 := if bgBig y then f64w wP520 else f64w wOne64

/-- `σ/2`. -/
def bgH (neg : Bool) : Binary64 := if neg then f64w wHalf64 else f64w wMHalf

/-- `1/(12y) - 1/(360y³)`. -/
def bgC (y : Binary64) : Binary64 :=
  let q := f64w wOne64 / y
  q * (f64w wA12 - (q * q) * f64w wA360)

/-- `z ≈ P·Φ`. -/
def lgBigZ (nf : Bool) (L : L64Words) (neg : Bool) (y E : Binary64) : Binary64 :=
  let P := bgP y
  let s := y * P
  let Lr := lnK nf L y
  let D := Lr.1 - f64w wOne64
  let ph := s * D
  let pl := pdTP nf s D ph
  let h := bgH neg
  let a := s + h * P
  let m := (f64w wBgC0 + bgC y) + h * Lr.1
  ph + ((pl + (a * Lr.2 + m * P)) + E * P)

/-- `z·Q ≈ Φ`. -/
def lgBig (nf : Bool) (L : L64Words) (neg : Bool) (y E : Binary64) : Binary64 :=
  lgBigZ nf L neg y E * bgQ y

end Mathri.Lgamma
