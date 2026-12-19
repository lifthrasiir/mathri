/-
The promises of `log10p1`, `log10p1(x) = log10(1 + x)` (ISO C23 7.12.6.14, F.10.3.14).

The function is defined on `(-1, ∞)`, and every finite input there has a finite result (below `39`
in magnitude for binary32, `309` for binary64). The functions return it within the stated ulps, or
correctly rounded. The other inputs follow Annex F: `-1` gives `-∞` (the pole), every input below
`-1`, `-∞` included, gives a NaN, `+∞` gives `+∞`, NaN gives NaN, and `±0` give `±0`.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F32 FloatLib.Floats

/-- The function: `log10(1 + x)`. -/
noncomputable def l10p1 (x : ℝ) : ℝ := Real.logb 10 (1 + x)

/-! ## binary32 -/

/-- The pole, the inputs off the domain, `+∞` and `±0`. -/
def Log10p1Ends32 (f : Binary32 → Binary32) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0xbf800000) = ninf32 ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ -1 ≤ val x) → x ≠ inf32 → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` binary32 ulp of `log10(1 + x)` on every finite input of `(-1, ∞)`. -/
def Log10p1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x →
    Fin32 (f x) ∧ |val (f x) - l10p1 (val x)| ≤ 2 ^ p * ulp (l10p1 (val x))) ∧
  Log10p1Ends32 f

/-- A binary32 MathriIR function together with its `Log10p1Spec32`. -/
structure CertifiedLog10p1f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Log10p1Spec32 fn.run p

/-- Correct rounding: `RN(log10(1 + x))` on every finite input of `(-1, ∞)`. -/
def Log10p1Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (l10p1 (val x))) ∧
  Log10p1Ends32 f

/-- A binary32 MathriIR function together with its `Log10p1Spec32CR`. -/
structure CertifiedLog10p1fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Log10p1Spec32CR fn.run

/-- Correct rounding in the mode `m` (`F32.IsRound`: overflow and the sign of a zero as IEEE 754
has them) on every finite nonzero input of `(-1, ∞)`, and the ends. -/
def Log10p1Spec32RM (m : Mathri.IR.Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x → val x ≠ 0 → IsRound m (l10p1 (val x)) (f x)) ∧
  Log10p1Ends32 f

/-- The binary32 interval version: on every finite input of `(-1, ∞)` a strict enclosure of
`log10(1 + x)` (`[k, k]` at `x = 10^k - 1`, `[x, x]` at the signed zeros), `[-∞, -∞]` at `-1`,
`[+∞, +∞]` at `+∞`, NaN elsewhere. -/
def Log10p1Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x → EnclX (f x).1 (f x).2 (l10p1 (val x))) ∧
  f inf32 = (inf32, inf32) ∧
  f (ExecFloat.Binary.ofNatBits 0xbf800000) = (ninf32, ninf32) ∧
  (∀ x : Binary32, ¬ (Fin32 x ∧ -1 ≤ val x) → x ≠ inf32 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

/-- A binary32 MathriIR interval function together with its `Log10p1Spec32In`. -/
structure CertifiedLog10p1fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Log10p1Spec32In fn.run

/-! ## binary64 -/

/-- The pole, the inputs off the domain, `+∞` and `±0`. -/
def Log10p1Ends64 (f : Binary64 → Binary64) : Prop :=
  f (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = Mathri.F64.ninf64 ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ -1 ≤ F64.val x) → x ≠ Mathri.F64.inf64 →
    ExecFloat.Binary.isNaN (f x) = true) ∧
  f Mathri.F64.inf64 = Mathri.F64.inf64 ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x)

/-- Within `2^p` binary64 ulp of `log10(1 + x)` on every finite input of `(-1, ∞)`. -/
def Log10p1Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -1 < F64.val x →
    F64.Fin64 (f x) ∧ |F64.val (f x) - l10p1 (F64.val x)| ≤ 2 ^ p * F64.ulp (l10p1 (F64.val x))) ∧
  Log10p1Ends64 f

/-- A binary64 MathriIR function together with its `Log10p1Spec64`. -/
structure CertifiedLog10p1 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Log10p1Spec64 fn.run p

/-- Correct rounding: `RN(log10(1 + x))` on every finite input of `(-1, ∞)`. -/
def Log10p1Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -1 < F64.val x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (l10p1 (F64.val x))) ∧
  Log10p1Ends64 f

/-- A binary64 MathriIR function together with its `Log10p1Spec64CR`. -/
structure CertifiedLog10p1CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Log10p1Spec64CR fn.run

/-- The interval version of `log10p1`: on every finite input of `(-1, ∞)` a strict enclosure of
`log10(1 + x)` (`[k, k]` at `x = 10^k - 1`, `[x, x]` at the signed zeros), `[-∞, -∞]` at `-1`,
`[+∞, +∞]` at `+∞`, NaN elsewhere. -/
def Log10p1Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -1 < F64.val x → F64.EnclX (f x).1 (f x).2 (l10p1 (F64.val x))) ∧
  f Mathri.F64.inf64 = (Mathri.F64.inf64, Mathri.F64.inf64) ∧
  f (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = (Mathri.F64.ninf64, Mathri.F64.ninf64) ∧
  (∀ x : Binary64, ¬ (F64.Fin64 x ∧ -1 ≤ F64.val x) → x ≠ Mathri.F64.inf64 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `Log10p1Spec64In`. -/
structure CertifiedLog10p1In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Log10p1Spec64In fn.run

end Mathri.Log10p1
