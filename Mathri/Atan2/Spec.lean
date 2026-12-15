/-
The promises of `atan2` and `atan2f` (first argument `y`): `atan2(y, x)` is the argument of `x + iy`
(`Mathri.Real.atan2R`, in `(-π, π]`).

The special values follow ISO C Annex F: a NaN in gives a NaN; `atan2(±0, x)` is `±0` for `x`
with a clear sign bit (`+0` included) and `±RN(π)` otherwise (`-0` included); a finite `y ≠ 0`
gives `±RN(π/2)` at `x = ±0`, and `±0` or `±RN(π)` at `x = +∞` or `-∞`; `y = ±∞` gives
`±RN(π/2)` for a finite `x`, `±RN(π/4)` at `x = +∞` and `±RN(3π/4)` at `x = -∞`.
-/
module

public import Mathri.F32.Directed
public import Mathri.F64.Directed
import Mathri.F32.Ops
public import Mathri.F64.EFT
public import Mathri.IR
public import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.Atan2

open Mathri.F32 FloatLib.Floats
open Mathri.Real (atan2R)

/-- The data of a binary interchange format for the special values of `atan2`: the words of
`RN(π)`, `RN(π/2)`, `RN(π/4)`, `RN(3π/4)` and the sign bit. -/
structure A2Words where
  pi : ℕ
  pi2 : ℕ
  pi4 : ℕ
  pi34 : ℕ
  sgn : ℕ

def a2w32 : A2Words := ⟨0x40490fdb, 0x3fc90fdb, 0x3f490fdb, 0x4016cbe4, 0x80000000⟩

def a2w64 : A2Words :=
  ⟨0x400921fb54442d18, 0x3ff921fb54442d18, 0x3fe921fb54442d18, 0x4002d97c7f3321d2,
    0x8000000000000000⟩

/-- The special values of `atan2`, for a format with NaN test `nan`, finiteness `fin`, value
`v`, the word `bits` and its inverse `ofW`, and the words `K`; `sg y w` is the word `w` with the sign
of `y`. -/
def A2Ends {B : Type} (nan fin : B → Bool) (v : B → ℝ) (bits : B → ℕ) (ofW : ℕ → B)
    (K : A2Words) (f : B → B → B) : Prop :=
  let neg (y : B) : Bool := decide (K.sgn ≤ bits y)
  let sg (y : B) (w : ℕ) : B := ofW (if neg y then w + K.sgn else w)
  let inf (x : B) : Prop := fin x = false ∧ nan x = false
  -- a NaN in, a NaN out
  (∀ y x, (nan y = true ∨ nan x = true) → nan (f y x) = true) ∧
  -- `y = ±0`
  (∀ y x, fin y = true → v y = 0 → nan x = false →
    f y x = if neg x then sg y K.pi else y) ∧
  -- finite `y ≠ 0`, `x = ±0`
  (∀ y x, fin y = true → v y ≠ 0 → fin x = true → v x = 0 → f y x = sg y K.pi2) ∧
  -- finite `y ≠ 0`, `x = ±∞`
  (∀ y x, fin y = true → v y ≠ 0 → inf x → f y x = if neg x then sg y K.pi else sg y 0) ∧
  -- `y = ±∞`
  (∀ y x, inf y → nan x = false →
    f y x = if fin x then sg y K.pi2 else if neg x then sg y K.pi34 else sg y K.pi4)

/-- `atan2f` on NaN, zeros and infinities. -/
def Atan2Ends32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits a2w32 f

/-- Within `2^p` binary32 ulp of `atan2(y, x)` on finite `y ≠ 0`, `x ≠ 0`. -/
def Atan2Spec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ y x : Binary32, Fin32 y → Fin32 x → val y ≠ 0 → val x ≠ 0 →
    Fin32 (f y x) ∧
      |val (f y x) - atan2R (val y) (val x)| ≤ 2 ^ p * ulp (atan2R (val y) (val x))) ∧
  Atan2Ends32 f

/-- Correct rounding: `RN(atan2(y, x))` on finite `y ≠ 0`, `x ≠ 0`. -/
def Atan2Spec32CR (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ y x : Binary32, Fin32 y → Fin32 x → val y ≠ 0 → val x ≠ 0 →
    Fin32 (f y x) ∧
      val (f y x) = Formats.BinaryInterchange.Model.roundAt fmt (atan2R (val y) (val x))) ∧
  Atan2Ends32 f

/-- `atan2` on NaN, zeros and infinities. -/
def Atan2Ends64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits a2w64 f

/-- Within `2^p` binary64 ulp of `atan2(y, x)` on finite `y ≠ 0`, `x ≠ 0`. -/
def Atan2Spec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ y x : Binary64, F64.Fin64 y → F64.Fin64 x → F64.val y ≠ 0 → F64.val x ≠ 0 →
    F64.Fin64 (f y x) ∧
      |F64.val (f y x) - atan2R (F64.val y) (F64.val x)| ≤
        2 ^ p * F64.ulp (atan2R (F64.val y) (F64.val x))) ∧
  Atan2Ends64 f

/-- Correct rounding: `RN(atan2(y, x))` on finite `y ≠ 0`, `x ≠ 0`. -/
def Atan2Spec64CR (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ y x : Binary64, F64.Fin64 y → F64.Fin64 x → F64.val y ≠ 0 → F64.val x ≠ 0 →
    F64.Fin64 (f y x) ∧
      F64.val (f y x) =
        Formats.BinaryInterchange.Model.roundAt F64.fmt (atan2R (F64.val y) (F64.val x))) ∧
  Atan2Ends64 f

/-- The interval version of `atan2f`: on finite nonzero `y`, `x` a strict enclosure of
`atan2(y, x)` (`Mathri.F32.EnclX`); `[NaN, NaN]` on a NaN; on the other zeros and infinities the
ends of the value of ISO C Annex F: `[y, y]` for `atan2(±0, x)` at an `x` with a clear sign bit,
else the words `[w - 1, w]` around `π`, `π/2`, `π/4` or `3π/4` (`w` the word of the rounding to
nearest, which lies above), or `[0, 0]`, negated and swapped for a `y` with its sign bit set. -/
def Atan2Spec32In (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  let neg (y : Binary32) : Bool := decide (0x80000000 ≤ ExecFloat.Binary.toNatBits y)
  let sgE (y : Binary32) (l h : ℕ) : Binary32 × Binary32 :=
    if neg y then (ExecFloat.Binary.ofNatBits (h + 0x80000000), ExecFloat.Binary.ofNatBits (l + 0x80000000))
    else (ExecFloat.Binary.ofNatBits l, ExecFloat.Binary.ofNatBits h)
  let inf (x : Binary32) : Prop := ExecFloat.Binary.isFinite x = false ∧ ExecFloat.Binary.isNaN x = false
  (∀ y x, Fin32 y → Fin32 x → val y ≠ 0 → val x ≠ 0 →
    EnclX (f y x).1 (f y x).2 (atan2R (val y) (val x))) ∧
  (∀ y x, (ExecFloat.Binary.isNaN y = true ∨ ExecFloat.Binary.isNaN x = true) →
    ExecFloat.Binary.isNaN (f y x).1 = true ∧ ExecFloat.Binary.isNaN (f y x).2 = true) ∧
  (∀ y x, Fin32 y → val y = 0 → ExecFloat.Binary.isNaN x = false →
    f y x = if neg x then sgE y 0x40490fda 0x40490fdb else (y, y)) ∧
  (∀ y x, Fin32 y → val y ≠ 0 → Fin32 x → val x = 0 → f y x = sgE y 0x3fc90fda 0x3fc90fdb) ∧
  (∀ y x, Fin32 y → val y ≠ 0 → inf x →
    f y x = if neg x then sgE y 0x40490fda 0x40490fdb else sgE y 0 0) ∧
  (∀ y x, inf y → ExecFloat.Binary.isNaN x = false →
    f y x = if ExecFloat.Binary.isFinite x then sgE y 0x3fc90fda 0x3fc90fdb
      else if neg x then sgE y 0x4016cbe3 0x4016cbe4 else sgE y 0x3f490fda 0x3f490fdb)

/-- A binary32 `atan2` (first argument `y`) with its `Atan2Spec32`. -/
structure CertifiedAtan2f where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Atan2Spec32 fn.run p

structure CertifiedAtan2fCR where
  fn : Mathri.IR.Fn2
  theorem_ : String
  sound : Atan2Spec32CR fn.run

structure CertifiedAtan2fIn where
  fn : Mathri.IR.Fn2I
  theorem_ : String
  sound : Atan2Spec32In fn.run

structure CertifiedAtan2 where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Atan2Spec64 fn.run p

/-- The correctly rounded binary64 `atan2`, which can fail (`Mathri.IR.Exp.fail`): `sound` on the
TMD axiom; `noFail`, that no run fails, on the same axiom; `exact`, on no axiom, that every run
that does not fail is correctly rounded (or a special value). -/
structure CertifiedAtan2CR where
  fn : Mathri.IR.Fn2D
  theorem_ : String
  sound : Atan2Spec64CR fn.run
  noFail : ∀ y x, fn.fails y x = false
  exact : ∀ y x : Binary64, fn.fails y x = false → F64.Fin64 y → F64.Fin64 x → F64.val y ≠ 0 →
    F64.val x ≠ 0 → F64.Fin64 (fn.run y x) ∧
      F64.val (fn.run y x) =
        Formats.BinaryInterchange.Model.roundAt F64.fmt (atan2R (F64.val y) (F64.val x))


/-- The interval version of `atan2`: as `Atan2Spec32In`, with the binary64 words; the roundings
to nearest of `π`, `π/2`, `π/4` and `3π/4` lie below, so their ends are the words `[w, w + 1]`. -/
def Atan2Spec64In (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  let neg (y : Binary64) : Bool := decide (0x8000000000000000 ≤ ExecFloat.Binary.toNatBits y)
  let sgE (y : Binary64) (l h : ℕ) : Binary64 × Binary64 :=
    if neg y then (ExecFloat.Binary.ofNatBits (h + 0x8000000000000000),
      ExecFloat.Binary.ofNatBits (l + 0x8000000000000000))
    else (ExecFloat.Binary.ofNatBits l, ExecFloat.Binary.ofNatBits h)
  let inf (x : Binary64) : Prop :=
    ExecFloat.Binary.isFinite x = false ∧ ExecFloat.Binary.isNaN x = false
  (∀ y x, F64.Fin64 y → F64.Fin64 x → F64.val y ≠ 0 → F64.val x ≠ 0 →
    F64.EnclX (f y x).1 (f y x).2 (atan2R (F64.val y) (F64.val x))) ∧
  (∀ y x, (ExecFloat.Binary.isNaN y = true ∨ ExecFloat.Binary.isNaN x = true) →
    ExecFloat.Binary.isNaN (f y x).1 = true ∧ ExecFloat.Binary.isNaN (f y x).2 = true) ∧
  (∀ y x, F64.Fin64 y → F64.val y = 0 → ExecFloat.Binary.isNaN x = false →
    f y x = if neg x then sgE y 0x400921fb54442d18 0x400921fb54442d19 else (y, y)) ∧
  (∀ y x, F64.Fin64 y → F64.val y ≠ 0 → F64.Fin64 x → F64.val x = 0 →
    f y x = sgE y 0x3ff921fb54442d18 0x3ff921fb54442d19) ∧
  (∀ y x, F64.Fin64 y → F64.val y ≠ 0 → inf x →
    f y x = if neg x then sgE y 0x400921fb54442d18 0x400921fb54442d19 else sgE y 0 0) ∧
  (∀ y x, inf y → ExecFloat.Binary.isNaN x = false →
    f y x = if ExecFloat.Binary.isFinite x then sgE y 0x3ff921fb54442d18 0x3ff921fb54442d19
      else if neg x then sgE y 0x4002d97c7f3321d2 0x4002d97c7f3321d3
      else sgE y 0x3fe921fb54442d18 0x3fe921fb54442d19)

/-- A binary64 interval `atan2` (first argument `y`) with its `Atan2Spec64In`. -/
structure CertifiedAtan2In where
  fn : Mathri.IR.Fn2DI
  theorem_ : String
  sound : Atan2Spec64In fn.run

end Mathri.Atan2
