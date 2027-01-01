/-
`J_ν(x)` or `Y_ν(x)` for `x ≥ 24` in binary64, from a binary32 `x`: `±sin r` times an amplitude, with `r = x + φ(x) - c` modulo π
(`farV`, `farIR`), in the rounding mode `m`.

    y  = 16/x, y2 = y², y4 = y2²
    ρ  = F·(π/2^65) + y·p(y2)        -- r/2: F the reduced x (Mathri.Special.BesselJ.F32.Red), y·p(y2) = φ(x)/2
    s  = ρ·S(ρ²)                     -- sin(2ρ)
    v  = ±√y·b(y2)·s                 -- the sign is the top bit of the quotient word
-/
module

public import Mathri.Special.BesselJ.F32.Red
public import Mathri.Special.BesselI.F32.Row
public import Mathri.Special.BesselK.F32.Small
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 Mathri.Special.RiemannZeta Mathri.Special.BesselI.F32 FloatLib.Floats

/-- The constants: the offset of the reduction and the coefficients of the phase, the amplitude and the sine. -/
structure FarW where
  D : BitVec 64
  p : List ℕ
  b : List ℕ
  s : List ℕ

/-- `π/2^65`. -/
def wPi : ℕ := 0x3bf921fb54442d18

/-- `ρ` from the remainder `F` and `y`. -/
def rhoV (m : Mode) (fma : Bool) (p : List ℕ) (F : BitVec 64) (y : Binary64) : Binary64 :=
  maM m fma (cvt64M m F) (ExecFloat.Binary.ofNatBits wPi) (mul64M m y (est m fma (pw3M m (mul64M m y y)) 3 (fls p)))

/-- `sin(2ρ)`. -/
def snV (m : Mode) (fma : Bool) (s : List ℕ) (r : Binary64) : Binary64 := mul64M m r (est m fma (pw3M m (mul64M m r r)) 3 (fls s))

/-- The amplitude. -/
def amV (m : Mode) (fma : Bool) (b : List ℕ) (y : Binary64) : Binary64 :=
  mul64M m (sqrt64M m y) (est m fma (pw3M m (mul64M m y y)) 2 (fls b))

/-- The value before the sign. -/
def farW (m : Mode) (fma : Bool) (W : FarW) (G : BitVec 64) (y : Binary64) : Binary64 :=
  mul64M m (amV m fma W.b y) (snV m fma W.s (rhoV m fma W.p (redF G) y))

/-- The value; `ux` is the word of `|x|`. -/
def farV (m : Mode) (fma : Bool) (HI MID : List (BitVec 64)) (W : FarW) (ux : BitVec 32) (a : Binary64) : Binary64 :=
  let G := redG HI MID W.D ux
  ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
    (farW m fma W G (div64M m (ExecFloat.Binary.ofNatBits 0x4030000000000000) a)))) ^^^ (G &&& 0x8000000000000000#64)).toNat

end Mathri.Special.BesselJ.F32
