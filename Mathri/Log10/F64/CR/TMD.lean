/-
The one axiom of the correctly rounded binary64 `log10`: the table-maker's dilemma.

For a finite binary64 `x > 0` other than `log10HardX = 0x1.e12d66744ff81p+429`, every real within
`2^-119·|log10 x|` of `log10 x` rounds to nearest the same way as `log10 x`; `log10(log10HardX)`
rounds to `log10HardY = 0x1.02d4f53729e45p+7`. The other inputs give `-∞`, `+∞` or NaN and need no
axiom. At `x = 10^k`, `log10 x = k` and the statement holds trivially.

As the axioms of `log` and `log2`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `log10`, whose results CORE-MATH lists in
`src/binary64/log10/log10.wc` (https://gitlab.inria.fr/core-math/core-math) as inputs.

Audit: `tools/tmd/tmd_log10.c` (from `tools/tmd/tmd_log.c`) recomputes every listed
input with MPFR, and the `2^21` inputs around `1` and around `2^-1022`. `log10HardX` is the one
exception: `log10 x` is within `2^-121.78·|log10 x|` of a midpoint, above it, and the tool checks its
rounding. Of the others, the closest is `0x1.ed8c87c3bf5cfp-49`, at `2^-115.91·|log10 x|`. The
bound `2^-119` leaves three bits for inputs the searches might have missed; it is what the accurate
path reaches (`2^-120 + 2^-180`, `Mathri.Log10.lgT_err`).

    cc -O2 -o tmd_log10 tools/tmd/tmd_log10.c -lmpfr -lgmp
    ./tmd_log10 core-math/src/binary64/log10/log10.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The word of the one input too close to a midpoint, `0x1.e12d66744ff81p+429`. -/
def log10HardX : ℕ := 0x5ace12d66744ff81

/-- The word of `RN(log10(log10HardX))`, `0x1.02d4f53729e45p+7`. -/
def log10HardY : ℕ := 0x40602d4f53729e45

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def log10B (x : ℝ) : ℝ := |Real.logb 10 x| / 2 ^ 119

/-- The statement of the axiom. -/
def Log10TMD : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x → ExecFloat.Binary.toNatBits x ≠ log10HardX →
    Model.roundAt fmt (Real.logb 10 (val x) - log10B (val x)) =
      Model.roundAt fmt (Real.logb 10 (val x) + log10B (val x))) ∧
  Model.roundAt fmt (Real.logb 10 (val (ExecFloat.Binary.ofNatBits log10HardX : Binary64))) =
    val (ExecFloat.Binary.ofNatBits log10HardY : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tmd_log10.c`. -/
axiom log10_tmd : Log10TMD

end Mathri.TMD
