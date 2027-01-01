/-
The one axiom of the correctly rounded binary64 `exp2`: the table-maker's dilemma.

For a finite binary64 `x` with `-1075 < x < 1024` and `|x| ≥ 2^-56`, every real within
`2^-118·2^x` of `2^x` rounds to nearest the same way as `2^x`, on the subnormal grid included. Inputs
below `2^-56` in magnitude need no axiom (`2^x` rounds to `1` there), and outside the range the
result is `+∞` or `+0`.

As the axioms of `sin` and `tan`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `exp2`, whose results CORE-MATH lists in
`src/binary64/exp2/exp2.wc` (https://gitlab.inria.fr/core-math/core-math), inputs of both signs.
Integers are no hard cases: `2^x` is a binary64 number there.

Audit: `tools/tmd/tmd_exp2.c` recomputes every listed input with MPFR, and the `2^21` inputs around each
of the two crossings of tiny inputs with the midpoints `1 - 2^-54` and `1 + 2^-53`. The closest is
`0x1.e4596526bf94dp-10`, at `2^-112.54·2^x` (CORE-MATH's `exp2.c` returns it from a table). The
bound `2^-118` leaves five bits for inputs the searches might have missed.

    cc -O2 -o tmd_exp2 tools/tmd/tmd_exp2.c -lmpfr -lgmp
    ./tmd_exp2 core-math/src/binary64/exp2/exp2.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def exp2B (x : ℝ) : ℝ := (2 : ℝ) ^ x / 2 ^ 118

/-- The statement of the axiom. -/
def Exp2TMD : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 < val x → val x < 1024 → 1 / 2 ^ 56 ≤ |val x| →
    Model.roundAt fmt ((2 : ℝ) ^ val x - exp2B (val x)) =
      Model.roundAt fmt ((2 : ℝ) ^ val x + exp2B (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp2.c`. -/
axiom exp2_tmd : Exp2TMD

end Mathri.TMD
