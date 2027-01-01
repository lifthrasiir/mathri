/-
The one axiom of `mathri_log2_in`: the strict table-maker's dilemma of binary64 `log2`.

For a finite binary64 `x > 0` that is no power of two, no finite binary64 lies within
`2^-114·|log2 x|` of `log2 x`. This is the axiom `Mathri.TMD.log2_tmd` of `mathri_log2_cr` with
binary64 numbers in place of the midpoints between them, and the same bound `log2B`. It leaves out
the powers of two, where `log2 x` is an integer, a binary64 number, which the program takes on a path
of its own.

As `log2_tmd`, it is not decided here. It rests on the same published searches for hard-to-round
cases of binary64 `log2`, whose results CORE-MATH lists in `src/binary64/log2/log2.wc`
(https://gitlab.inria.fr/core-math/core-math) as significands. These searches look for inputs near
binary64 numbers as well as midpoints, for all rounding modes (BaCSeL's `-rnd_mode all`,
`doc/bacsel.txt`).

Audit: `tools/tmd/tmd_log2.c in` recomputes every listed significand at every exponent with MPFR, and
the `2^21` inputs around `1` and around `2^-1022`. The closest is `0x0.585557dd6216dp-1022`, at
`2^-109.37·|log2 x|`. The bound `2^-114` leaves four bits for inputs the searches might have missed.

    cc -O2 -o tmd_log2 tools/tmd/tmd_log2.c -lmpfr -lgmp
    ./tmd_log2 in core-math/src/binary64/log2/log2.wc   # prints OK and exits with 0
-/
module

public import Mathri.Log2.F64.CR.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of the axiom. -/
def Log2InTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x → (∀ n : ℤ, val x ≠ (2 : ℝ) ^ n) →
    ∀ y : Binary64, Fin64 y → log2B (val x) < |val y - Real.logb 2 (val x)|

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_log2.c in`. -/
axiom log2_in_tmd : Log2InTMD

end Mathri.TMD
