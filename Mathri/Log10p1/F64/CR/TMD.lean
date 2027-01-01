/-
The one axiom of the correctly rounded binary64 `log10p1`: the table-maker's dilemma.

For a finite binary64 `x > -1` other than `log10p1HardX = 0x1.e12d66744ff81p+429`, every real within
`2^-118·|log10(1 + x)|` of `log10(1 + x)` rounds to nearest the same way as `log10(1 + x)`;
`log10(1 + log10p1HardX)` rounds to `log10p1HardY = 0x1.02d4f53729e45p+7`. The other inputs give
`-∞`, `+∞` or NaN and need no axiom. At `x = 0` and `x = 10^k - 1`, `log10(1 + x)` is an integer, a
binary64 number, and the statement holds trivially. Subnormal results are included: the interval
is relative to `|log10(1 + x)|`, the midpoints those of the subnormal grid.

As the axioms of `log10` and `log1p`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `log10p1`, whose results CORE-MATH lists in
`src/binary64/log10p1/log10p1.wc` (https://gitlab.inria.fr/core-math/core-math) as inputs.

Audit: `tools/tmd/tmd_log10p1.c` recomputes with MPFR (400 bits) every listed input and its two
neighbours, the `2^17` inputs on each side of `0`, `-1/2`, `±2^-1022`, `±2^-60`, `±2^-53`, `±2^-30`,
`±2^-26`, `±1`, `±2^53`, and the `2^13` on each side of every `10^k - 1` (`k ≤ 22`). The one input
within `2^-118` of a midpoint is `log10p1HardX`, at `2^-121.78·|log10(1 + x)|` (`log10`'s hard case:
`log10(1 + x)` and `log10 x` differ by `2^-437·|log10 x|` there); the tool checks its rounding. Of
the others, the closest is `0x1.c295d530e7d8fp+184`, at `2^-115.73`. The bound `2^-118` leaves two
bits for inputs the searches might have missed.

    cc -O2 -o tmd_log10p1 tools/tmd/tmd_log10p1.c -lmpfr -lgmp
    ./tmd_log10p1 core-math/src/binary64/log10p1/log10p1.wc     # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops
public import Mathri.Log10p1.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 Mathri.Log10p1 FloatLib.Floats Formats.BinaryInterchange

/-- The word of the one input too close to a midpoint, `0x1.e12d66744ff81p+429`. -/
def log10p1HardX : ℕ := 0x5ace12d66744ff81

/-- The word of `RN(log10(1 + log10p1HardX))`, `0x1.02d4f53729e45p+7`. -/
def log10p1HardY : ℕ := 0x40602d4f53729e45

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def log10p1B (x : ℝ) : ℝ := |l10p1 x| / 2 ^ 118

/-- The statement of the axiom. -/
def Log10p1TMD : Prop :=
  (∀ x : Binary64, Fin64 x → -1 < val x → ExecFloat.Binary.toNatBits x ≠ log10p1HardX →
    Model.roundAt fmt (l10p1 (val x) - log10p1B (val x)) =
      Model.roundAt fmt (l10p1 (val x) + log10p1B (val x))) ∧
  Model.roundAt fmt (l10p1 (val (ExecFloat.Binary.ofNatBits log10p1HardX : Binary64))) =
    val (ExecFloat.Binary.ofNatBits log10p1HardY : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_log10p1.c`. -/
axiom log10p1_tmd : Log10p1TMD

end Mathri.TMD
