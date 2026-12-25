/-
What the binary32 activation functions `silu` and `gelu` promise (`Mathri.Special.Silu.Spec`,
`Mathri.Special.Gelu.Spec`), for a real function `F` with `F(x)/x` between `0` and `1`, tending to `0` at `-∞`
and to `1` at `+∞`:

* `ActSpec32 F f p`: within `2^p` binary32 ulp of `F(x)` on every finite input;
* `ActSpec32CR F f`: `F(x)` correctly rounded to nearest-even;
* `ActSpec32RM m F f`: correctly rounded in the mode `m`;
* `ActSpec32In F f`: a strict enclosure;

each with `±0 → ±0`, `+∞ → +∞`, `-∞ → -0` (the limit, from below) and NaN for NaN.
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.Special
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.Silu

open Mathri.F32 FloatLib.Floats

/-- The binary32 `-0`. -/
def nzero32 : Binary32 := ExecFloat.Binary.ofNatBits 0x80000000

/-- The special inputs: NaN, `±∞` and `±0`. -/
def ActEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = nzero32 ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x)

/-- Within `2^p` ulp of `F(x)` on every finite input. -/
def ActSpec32 (F : ℝ → ℝ) (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧ |val (f x) - F (val x)| ≤ 2 ^ p * ulp (F (val x))) ∧ ActEnds32 f

/-- Correct rounding to nearest-even: `RN(F(x))` on every finite input. -/
def ActSpec32CR (F : ℝ → ℝ) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x →
    Fin32 (f x) ∧
      val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (F (val x))) ∧ ActEnds32 f

/-- Correct rounding in the mode `m`, on every finite nonzero input. -/
def ActSpec32RM (m : Mathri.IR.Mode) (F : ℝ → ℝ) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x ≠ 0 → IsRound m (F (val x)) (f x)) ∧ ActEnds32 f

/-- The interval version: on every finite input a strict enclosure of `F(x)` (`Mathri.F32.EnclX`:
the ends differ only when `F(x)` is no binary32, so that they are its directed roundings), `[x, x]`
at the signed zeros, `[+∞, +∞]` at `+∞`, `[-0, -0]` at `-∞`, NaN for NaN. -/
def ActSpec32In (F : ℝ → ℝ) (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → EnclX (f x).1 (f x).2 (F (val x))) ∧
  f inf32 = (inf32, inf32) ∧ f ninf32 = (nzero32, nzero32) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x))

end Mathri.Special.Silu
