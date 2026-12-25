/-
The promises of `acot`, the inverse cotangent `arctan(1/x)`: the odd branch, with values in
`[-π/2, π/2]` and a jump at `0`.

`+0` gives `RN(π/2)` and `-0` its negation, `±∞` give `±0`, NaN gives NaN. The result never
overflows; it is subnormal for the largest `x`.
-/
module

public import Mathri.IR
public import Mathri.F32.Directed
public import Mathri.F32.Special
public import Mathri.F64.EFT
public import Mathri.F64.Special

@[expose] public section

namespace Mathri.Special.Acot

open FloatLib.Floats

/-- `arctan(1/v)`. -/
noncomputable def acotR (v : ℝ) : ℝ := Real.arctan v⁻¹

/-- `acotf` on `±0`, `±∞` and NaN. -/
def AcotEnds32 (f : Binary32 → Binary32) : Prop :=
  f F32.zero32 = ExecFloat.Binary.ofNatBits 0x3fc90fdb ∧
  f (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0xbfc90fdb ∧
  f F32.inf32 = F32.zero32 ∧ f F32.ninf32 = ExecFloat.Binary.ofNatBits 0x80000000 ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `acot x` on every finite `x ≠ 0`, and the ends. -/
def AcotSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
    F32.Fin32 (f x) ∧ |F32.val (f x) - acotR (F32.val x)| ≤ 2 ^ p * F32.ulp (acotR (F32.val x))) ∧
  AcotEnds32 f

/-- Correct rounding: `RN(acot x)` on every finite `x ≠ 0`, and the ends. -/
def AcotSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
    F32.Fin32 (f x) ∧
      F32.val (f x) = Formats.BinaryInterchange.Model.roundAt F32.fmt (acotR (F32.val x))) ∧
  AcotEnds32 f

/-- The interval version of `acotf`: a strict enclosure of `acot x` (`Mathri.F32.EnclX`) on every
finite `x ≠ 0`, the binary32 around `±π/2` at `±0`, `[±0, ±0]` at `±∞`, `[NaN, NaN]` at NaN. -/
def AcotSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 → F32.EnclX (f x).1 (f x).2 (acotR (F32.val x))) ∧
  f F32.zero32 = (ExecFloat.Binary.ofNatBits 0x3fc90fda, ExecFloat.Binary.ofNatBits 0x3fc90fdb) ∧
  f (ExecFloat.Binary.ofNatBits 0x80000000) =
    (ExecFloat.Binary.ofNatBits 0xbfc90fdb, ExecFloat.Binary.ofNatBits 0xbfc90fda) ∧
  f F32.inf32 = (F32.zero32, F32.zero32) ∧
  f F32.ninf32 = (ExecFloat.Binary.ofNatBits 0x80000000, ExecFloat.Binary.ofNatBits 0x80000000) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- `acot` on `±0`, `±∞` and NaN. -/
def AcotEnds64 (f : Binary64 → Binary64) : Prop :=
  f F64.zero64 = ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18 ∧
  f (ExecFloat.Binary.ofNatBits 0x8000000000000000) = ExecFloat.Binary.ofNatBits 0xbff921fb54442d18 ∧
  f F64.inf64 = F64.zero64 ∧ f F64.ninf64 = ExecFloat.Binary.ofNatBits 0x8000000000000000 ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `acot x` on every finite `x ≠ 0`, and the ends. -/
def AcotSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x ≠ 0 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - acotR (F64.val x)| ≤ 2 ^ p * F64.ulp (acotR (F64.val x))) ∧
  AcotEnds64 f

/-- A binary32 MathriIR function together with its `AcotSpec32CR`. -/
structure CertifiedAcotfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : AcotSpec32CR fn.run

/-- A binary32 MathriIR interval function together with its `AcotSpec32In`. -/
structure CertifiedAcotfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : AcotSpec32In fn.run

/-- A binary64 MathriIR function together with its `AcotSpec64`. -/
structure CertifiedAcot where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AcotSpec64 fn.run p

end Mathri.Special.Acot
