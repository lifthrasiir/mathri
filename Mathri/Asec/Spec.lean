/-
The promises of `asec`, the inverse secant `arccos(1/x)`.

`asec x` is defined for `|x| ≥ 1`, with values in `[0, π]`; `asec 1 = +0`. `±∞` give `RN(π/2)`, every `x`
in `(-1, 1)` (`±0` included) and NaN give NaN. No result is subnormal.
-/
module

public import Mathri.IR
public import Mathri.F32.EFT
public import Mathri.F32.Special
public import Mathri.F64.EFT
public import Mathri.F64.Special

@[expose] public section

namespace Mathri.Asec

open FloatLib.Floats

/-- `arccos(1/v)`. -/
noncomputable def asecR (v : ℝ) : ℝ := Real.arccos v⁻¹

/-- `asecf` at `1`, on `±∞`, inside `(-1, 1)` and on NaN. -/
def AsecEnds32 (f : Binary32 → Binary32) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x3f800000) = F32.zero32 ∧
  f F32.inf32 = ExecFloat.Binary.ofNatBits 0x3fc90fdb ∧
  f F32.ninf32 = ExecFloat.Binary.ofNatBits 0x3fc90fdb ∧
  (∀ x : Binary32, F32.Fin32 x → |F32.val x| < 1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `asec x` on every finite `|x| ≥ 1` but `1`, and the ends. -/
def AsecSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 1 ≤ |F32.val x| → F32.val x ≠ 1 →
    F32.Fin32 (f x) ∧ |F32.val (f x) - asecR (F32.val x)| ≤ 2 ^ p * F32.ulp (asecR (F32.val x))) ∧
  AsecEnds32 f

/-- `asec` at `1`, on `±∞`, inside `(-1, 1)` and on NaN. -/
def AsecEnds64 (f : Binary64 → Binary64) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = F64.zero64 ∧
  f F64.inf64 = ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18 ∧
  f F64.ninf64 = ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18 ∧
  (∀ x : Binary64, F64.Fin64 x → |F64.val x| < 1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `asec x` on every finite `|x| ≥ 1` but `1`, and the ends. -/
def AsecSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 1 ≤ |F64.val x| → F64.val x ≠ 1 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - asecR (F64.val x)| ≤ 2 ^ p * F64.ulp (asecR (F64.val x))) ∧
  AsecEnds64 f

/-- A binary32 MathriIR function together with its `AsecSpec32`. -/
structure CertifiedAsecf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : AsecSpec32 fn.run p

/-- A binary64 MathriIR function together with its `AsecSpec64`. -/
structure CertifiedAsec where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : AsecSpec64 fn.run p

end Mathri.Asec
