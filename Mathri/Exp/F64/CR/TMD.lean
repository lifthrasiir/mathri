/-
The one axiom of the correctly rounded binary64 `exp`: the table-maker's dilemma.

For a finite binary64 `x` with `-1075·log 2 < x < 1024·log 2` and `|x| ≥ 2^-56`, every real within
`2^-118·e^x` of `e^x` rounds to nearest the same way as `e^x`, on the subnormal grid included.
Inputs below `2^-56` in magnitude need no axiom (`e^x` rounds to `1` there), and outside the range
the result is `+∞` or `+0`.

As the axiom of `exp2`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `exp`, whose results CORE-MATH lists in `src/binary64/exp/exp.wc`
(https://gitlab.inria.fr/core-math/core-math), inputs of both signs.

Audit: `tools/tmd/tmd_exp.c` recomputes every listed input with MPFR, the `2^21` inputs around each of
the two crossings of tiny inputs with the midpoints `1 - 2^-54` and `1 + 2^-53`, and those around
both ends of the range. The closest is `-0x1.12d31a20fb38bp+5`, at `2^-111.69·e^x`. The bound
`2^-118` leaves six bits for inputs the searches might have missed.

    cc -O2 -o tmd_exp tools/tmd/tmd_exp.c -lmpfr -lgmp
    ./tmd_exp core-math/src/binary64/exp/exp.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def expB (x : ℝ) : ℝ := Real.exp x / 2 ^ 118

/-- The statement of the axiom. -/
def ExpTMD : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 * Real.log 2 < val x → val x < 1024 * Real.log 2 →
    1 / 2 ^ 56 ≤ |val x| →
    Model.roundAt fmt (Real.exp (val x) - expB (val x)) =
      Model.roundAt fmt (Real.exp (val x) + expB (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp.c`. -/
axiom exp_tmd : ExpTMD

end Mathri.TMD
