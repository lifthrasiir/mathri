/-
The promises of `log1p` (C23 also names it `logp1`): `log1p x = log(1 + x)`, defined on `(-1, ∞)`.
As ISO C Annex F has it: `log1p(±0) = ±0`, `log1p(-1) = -∞` (divide-by-zero), every input below
`-1`, `-∞` included, gives a NaN (invalid), `log1p(+∞) = +∞`, NaN gives NaN.
-/
module

public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.IR

@[expose] public section

namespace Mathri.Log1p

open FloatLib.Floats

/-! ## binary32 -/

section
open Mathri.F32

/-- `log1pf` at `-1`, off its domain, on NaN, `+∞` and `±0`. -/
def Log1pEnds32 (f : Binary32 → Binary32) : Prop :=
  f inf32 = inf32 ∧ f (ExecFloat.Binary.ofNatBits 0xbf800000) = ninf32 ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ -1 ≤ val x) → x ≠ inf32 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `log(1 + x)` on every finite input of `(-1, ∞)`. -/
def Log1pSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x →
    Fin32 (f x) ∧ |val (f x) - Real.log (1 + val x)| ≤ 2 ^ p * ulp (Real.log (1 + val x))) ∧
  Log1pEnds32 f

/-- Correct rounding: `RN(log(1 + x))` on every finite input of `(-1, ∞)`. -/
def Log1pSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.log (1 + val x))) ∧
  Log1pEnds32 f

/-- A binary32 MathriIR function together with its `Log1pSpec32`. -/
structure CertifiedLog1pf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Log1pSpec32 fn.run p

structure CertifiedLog1pfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Log1pSpec32CR fn.run

/-- The interval version of `log1pf`: on every finite input of `(-1, ∞)` a strict enclosure of
`log(1 + x)` (`[x, x]` at the signed zeros), `[-∞, -∞]` at `-1`, `[+∞, +∞]` at `+∞`, NaN elsewhere. -/
def Log1pSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x → EnclX (f x).1 (f x).2 (Real.log (1 + val x))) ∧
  f inf32 = (inf32, inf32) ∧
  f (ExecFloat.Binary.ofNatBits 0xbf800000) = (ninf32, ninf32) ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ -1 ≤ val x) → x ≠ inf32 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- A binary32 MathriIR interval function together with its `Log1pSpec32In`. -/
structure CertifiedLog1pfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Log1pSpec32In fn.run

end

/-! ## binary64 -/

section
open Mathri.F64

/-- `log1p` at `-1`, off its domain, on NaN, `+∞` and `±0`. -/
def Log1pEnds64 (f : Binary64 → Binary64) : Prop :=
  f inf64 = inf64 ∧ f (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = ninf64 ∧
  (∀ x : Binary64, ¬ (Fin64 x ∧ -1 ≤ val x) → x ≠ inf64 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `log(1 + x)` on every finite input of `(-1, ∞)`. -/
def Log1pSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → -1 < val x →
    Fin64 (f x) ∧ |val (f x) - Real.log (1 + val x)| ≤ 2 ^ p * ulp (Real.log (1 + val x))) ∧
  Log1pEnds64 f

/-- Correct rounding: `RN(log(1 + x))` on every finite input of `(-1, ∞)`. -/
def Log1pSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → -1 < val x →
    Fin64 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.log (1 + val x))) ∧
  Log1pEnds64 f

/-- A binary64 MathriIR function together with its `Log1pSpec64`. -/
structure CertifiedLog1p where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Log1pSpec64 fn.run p

structure CertifiedLog1pCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Log1pSpec64CR fn.run

/-- The interval version of `log1p`: on every finite input of `(-1, ∞)` a strict enclosure of
`log(1 + x)` (`[x, x]` at the signed zeros), `[-∞, -∞]` at `-1`, `[+∞, +∞]` at `+∞`, NaN elsewhere. -/
def Log1pSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → -1 < val x → EnclX (f x).1 (f x).2 (Real.log (1 + val x))) ∧
  f inf64 = (inf64, inf64) ∧
  f (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = (ninf64, ninf64) ∧
  (∀ x : Binary64, ¬ (Fin64 x ∧ -1 ≤ val x) → x ≠ inf64 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `Log1pSpec64In`. -/
structure CertifiedLog1pIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Log1pSpec64In fn.run

end

end Mathri.Log1p
