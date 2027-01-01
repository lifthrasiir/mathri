/-
The one axiom of `mathri_exp2_in`: the strict table-maker's dilemma of binary64 `exp2`.

For a finite binary64 `x` with `-1075 < x < 1024`, `|x| ≥ 2^-56` and `x` no integer, no finite
binary64 lies within `2^-118·2^x` of `2^x`, on the subnormal grid included. This is the axiom
`Mathri.TMD.exp2_tmd` of `mathri_exp2_cr` with binary64 numbers in place of the midpoints between
them, and the same bound `exp2B`. It leaves out the inputs where `2^x` is exact or nearly so, which
the program takes on its own paths: the integers, where `2^x` is a binary64, and `|x| < 2^-56`, where
`2^x` lies within `2^-56` of `1`. Outside the range the result is beyond the finite binary64 values
or below the smallest positive one.

As `exp2_tmd`, it is not decided here. It rests on the same published searches for hard-to-round
cases of binary64 `exp2`, whose results CORE-MATH lists in `src/binary64/exp2/exp2.wc`
(https://gitlab.inria.fr/core-math/core-math). These searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes (BaCSeL's `-rnd_mode all`, `doc/bacsel.txt`). The list
has about as many entries of each kind in every binade of `x`, down to `2^-53`, below which `2^x`
crosses neither.

Audit: `tools/tmd/tmd_exp2.c in` recomputes every listed input with MPFR, and the `2^21` inputs around
each of the two crossings of tiny inputs with the binary64 numbers `1 - 2^-53` and `1 + 2^-52`. The
closest is `0x1.bfbbde44edfc5p-25`, at `2^-112.43·2^x`. The bound `2^-118` leaves five bits for
inputs the searches might have missed.

    cc -O2 -o tmd_exp2 tools/tmd/tmd_exp2.c -lmpfr -lgmp
    ./tmd_exp2 in core-math/src/binary64/exp2/exp2.wc   # prints OK and exits with 0
-/
module

public import Mathri.Exp2.F64.CR.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of the axiom. -/
def Exp2InTMD : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 < val x → val x < 1024 → 1 / 2 ^ 56 ≤ |val x| →
    (∀ n : ℤ, val x ≠ n) →
    ∀ y : Binary64, Fin64 y → exp2B (val x) < |val y - (2 : ℝ) ^ val x|

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp2.c in`. -/
axiom exp2_in_tmd : Exp2InTMD

end Mathri.TMD
