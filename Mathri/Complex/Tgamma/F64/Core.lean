/-
The program of the binary64 `ctgamma`, from any `clog` and `cexp` within 8 ulp in each part and the
correctly rounded `log`, `sinpi`, `cospi`, `sinh`, `cosh` and `tgamma`. Off the real axis, with
`w = z` right of 1/2 and `w = 1 - z` left of it:

* `Γ(w)` for `|w|` from 12 up is `exp(t)` by Stirling's formula, `t = (w - 1/2) log w - w + …`
  (`expoE`, with the terms of the Bernoulli series in `stirE`);
* nearer 0 it is `Γ(w + 12)/(w(w + 1)…(w + 11))`, where `(w + 12)^12` leaves the exponent, so that
  what remains of `t` is of the size of `w - 1/2`;
* left of 1/2, `Γ(z) = π/(sin(πz) Γ(1 - z))`. The parts of `sin(πz)`, times `2^500` and over the
  greater of them, come from `poleE`. They multiply the denominator near 0, and from `x = -11` down
  their logarithm goes into the exponent. From `|y| = 12` up `sin(πz)` is `(i/2) e^{-iπz}` or its
  mirror, all of it in the exponent.

Here: the constants and the program on binary64 values (`…F`). The MathriIR of its parts (`…E`), each
with its meaning, is in `Poly` and `Term`, the arms are in `Arm` and the whole in `Prog`.
-/
module

public import Mathri.Complex.Tgamma.Err
public import Mathri.Complex.Log.F64.Near

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Complex.Log (absE absF)

/-- A pair as the value of an expression. -/
abbrev tp (w : Binary64 × Binary64) : (Ty.tup [.f64, .f64]).denote := (w.1, w.2, ())

/-! ## Constants -/

/-- `√(2π)·e^-12`. -/
def cW : ℕ := 0x3ef0263e4815f79b
/-- `π/(√(2π)·e^-12)`. -/
def kW : ℕ := 0x4108e6770c4a653d
/-- `log(2π)/2`. -/
def hlW : ℕ := 0x3fed67f1c864beb5
/-- `log(2π)`. -/
def l2W : ℕ := 0x3ffd67f1c864beb5
/-- `log(2^500 π)`. -/
def lsW : ℕ := 0x4075bb7e3d494435
def piW : ℕ := 0x400921fb54442d18
def w12 : ℕ := 0x4028000000000000
def wm11 : ℕ := 0xc026000000000000
def wHalf : ℕ := 0x3fe0000000000000
def wOne : ℕ := 0x3ff0000000000000
/-- `2^500` and `2^-30`. -/
def wBig : ℕ := 0x5f30000000000000
def wTiny : ℕ := 0x3e10000000000000

/-- The coefficients of the Bernoulli series: the last, and the others from the last down. -/
def b11 : ℕ := 0xbf5f6ab0d9993c7d
def bern : List ℕ := [0x3f4b951e2b18ff23, 0xbf43813813813814, 0x3f4a01a01a01a01a, 0xbf66c16c16c16c17,
  0x3fb5555555555555]

/-- `1`, …, `11`. -/
def ints : List ℕ := [0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000, 0x4010000000000000,
  0x4014000000000000, 0x4018000000000000, 0x401c000000000000, 0x4020000000000000, 0x4022000000000000,
  0x4024000000000000, 0x4026000000000000]

/-! ## The parts, on binary64 values -/

/-- Horner's rule in `r`, from `h`. -/
def hornF (r : Binary64 × Binary64) : List ℕ → Binary64 × Binary64 → Binary64 × Binary64
  | [], h => h
  | c :: cs, h => hornF r cs ((cmF r h).1 + d64 c, (cmF r h).2)

/-- `1/(x + iy)`. -/
def invF (x y : Binary64) : Binary64 × Binary64 := (x / (x * x + y * y), -(y / (x * x + y * y)))

/-- The Bernoulli series `1/(12 z) - 1/(360 z^3) + …`. -/
def stirF (x y : Binary64) : Binary64 × Binary64 :=
  cmF (invF x y) (hornF (cmF (invF x y) (invF x y)) bern (d64 b11, d64 0))

/-- `p·Π(u + k + iv)`. -/
def prodF (u v : Binary64) : List ℕ → Binary64 × Binary64 → Binary64 × Binary64
  | [], p => p
  | k :: ks, p => prodF u v ks (cmF p (u + d64 k, v))

/-- `a^2`, `a^12`. -/
def sqF (a : Binary64 × Binary64) : Binary64 × Binary64 := cmF a a

def pow12F (a : Binary64 × Binary64) : Binary64 × Binary64 := sqF (sqF (cmF (sqF a) a))

/-- `(A + iv)·log(s + iv) - (u + iv) + stir(s + iv) + c`. -/
def expoF (lg : Binary64 → Binary64 → Binary64 × Binary64) (A u v s c : Binary64) :
    Binary64 × Binary64 :=
  let m := cmF (A, v) (lg s v)
  let t := stirF s v
  ((m.1 - u) + (t.1 + c), (m.2 - v) + t.2)

/-- `|d|^2`. -/
def nsqF (d : Binary64 × Binary64) : Binary64 := d.1 * d.1 + d.2 * d.2

/-- `K·f/D`. -/
def quoF (f : Binary64 × Binary64) (D K : Binary64) : Binary64 × Binary64 := (f.1 / D * K, f.2 / D * K)

/-- `K·n/d`. -/
def divF (n d : Binary64 × Binary64) (K : Binary64) : Binary64 × Binary64 :=
  quoF (cmF n (d.1, -d.2)) (nsqF d) K

/-- `2^500 sin(πx)`, `2^500 sinh(πy)`: linear below `2^-30`. -/
def oddF (f : Binary64 → Binary64) (x a : Binary64) : Binary64 :=
  if decide (absF x < d64 wTiny) = true then d64 piW * (x * d64 wBig) else f a * d64 wBig

/-- The parts of `2^500 sin(π(x + iy))`. -/
def poleF (sp cp sh ch : Binary64 → Binary64) (x y : Binary64) : Binary64 × Binary64 :=
  (oddF sp x x * ch (d64 piW * y), cp x * oddF sh y (d64 piW * y))

/-- The greater magnitude. -/
def maxF (a b : Binary64) : Binary64 := if decide (absF a < absF b) = true then absF b else absF a

/-! ## The arms -/

/-- Right of 1/2, near 0. -/
def smallF (lg ex : Binary64 → Binary64 → Binary64 × Binary64) (x y : Binary64) :
    Binary64 × Binary64 :=
  let T := expoF lg (x - d64 wHalf) x y (x + d64 w12) (d64 0)
  divF (cmF (pow12F (x + d64 w12, y)) (ex T.1 T.2)) (prodF x y ints (x, y)) (d64 cW)

/-- Right of 1/2, `|z| ≥ 12`. -/
def largeF (lg ex : Binary64 → Binary64 → Binary64 × Binary64) (x y : Binary64) :
    Binary64 × Binary64 :=
  let T := expoF lg (x - d64 wHalf) x y x (d64 hlW)
  ex T.1 T.2

/-- Left of 1/2, near 0: `(a, b)` is `2^500 sin(πz)`, `M` the greater part. -/
def rsmallF (lg ex : Binary64 → Binary64 → Binary64 × Binary64) (x y a b M : Binary64) :
    Binary64 × Binary64 :=
  let u := d64 wOne - x
  let T := expoF lg (d64 wHalf - x) u (-y) (u + d64 w12) (d64 0)
  let g := divF (cmF (prodF u (-y) ints (u, -y)) (ex (-T.1) (-T.2)))
    (cmF (pow12F (u + d64 w12, -y)) (a / M, b / M)) (d64 kW)
  (g.1 / M * d64 wBig, g.2 / M * d64 wBig)

/-- Left of -11, near the real axis. -/
def rpoleF (lg ex : Binary64 → Binary64 → Binary64 × Binary64) (ln : Binary64 → Binary64)
    (x y a b M : Binary64) : Binary64 × Binary64 :=
  let T := expoF lg (d64 wHalf - x) (d64 wOne - x) (-y) (d64 wOne - x) (d64 hlW)
  let L := lg (a / M) (b / M)
  ex (((d64 lsW - ln M) - L.1) - T.1) (-L.2 - T.2)

/-- Left of 1/2, `|y| ≥ 12`. -/
def rhighF (lg ex : Binary64 → Binary64 → Binary64 × Binary64) (x y : Binary64) :
    Binary64 × Binary64 :=
  let A := d64 wHalf - x
  let T := expoF lg A (d64 wOne - x) (-y) (d64 wOne - x) (d64 hlW)
  let p := d64 piW * A
  ex ((d64 l2W - d64 piW * absF y) - T.1) ((if decide (d64 0 < y) = true then -p else p) - T.2)

end Mathri.Complex.Tgamma.F64
