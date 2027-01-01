/-
The one axiom of `mathri_log2p1_in`: the strict table-maker's dilemma of binary64 `log2p1`.

For a finite binary64 `x > -1` other than the `2^n - 1`, no finite binary64 lies within
`2^-118·|log2(1 + x)|` of `log2(1 + x)`. This is the axiom `Mathri.TMD.log2p1_tmd` of
`mathri_log2p1_cr` with binary64 numbers in place of the midpoints between them, and the same bound
`log2p1B`. It leaves out the `2^n - 1` (`0` among them), where `log2(1 + x)` is an integer, a
binary64 number, which the program takes on a path of its own.

As `log2p1_tmd`, it is not decided here. It rests on the same published searches for hard-to-round
cases of binary64 `log2p1`, whose results CORE-MATH lists in `src/binary64/log2p1/log2p1.wc`
(https://gitlab.inria.fr/core-math/core-math); these searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes.

Audit: `tools/tmd/tmd_log2p1.c in` checks the inputs of `log2p1_tmd`'s audit against the nearest
binary64 instead of the nearest midpoint. The closest is `0x1.bde76c2db52fbp+91`, at
`2^-112.37·|log2(1 + x)|`. The bound `2^-118` leaves five bits for inputs the searches might have
missed.

    cc -O2 -o tmd_log2p1 tools/tmd/tmd_log2p1.c -lmpfr -lgmp
    ./tmd_log2p1 in core-math/src/binary64/log2p1/log2p1.wc   # prints OK and exits with 0
-/
module

public import Mathri.Log2p1.F64.CR.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 Mathri.Log2p1 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of the axiom. -/
def Log2p1InTMD : Prop :=
  ∀ x : Binary64, Fin64 x → -1 < val x → (∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1) →
    ∀ y : Binary64, Fin64 y → log2p1B (val x) < |val y - log2p1R (val x)|

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_log2p1.c in`. -/
axiom log2p1_in_tmd : Log2p1InTMD

end Mathri.TMD
