/-
The one axiom of the correctly rounded binary64 `expm1`: the table-maker's dilemma.

For a finite binary64 `x` with `|x| ≥ 2^-54`, `-0x1.2b708872320e2p+5 < x` and `x < 1024·log 2`,
every real within `2^-118·|e^x - 1|` of `e^x - 1` rounds to nearest the same way as `e^x - 1`.
Inputs below `2^-54` in magnitude need no axiom (`e^x - 1` rounds to `x` there,
`Mathri.Expm1.roundAt_expm1_tiny`), nor those from the lower end down (`e^x - 1` rounds to `-1`,
`Mathri.Expm1.roundAt_expm1_lo`), and from `1024·log 2` up the result is `+∞`.

As the axioms of `exp` and `sinh`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `expm1`, whose results CORE-MATH lists in
`src/binary64/expm1/expm1.wc` (https://gitlab.inria.fr/core-math/core-math): Lefèvre's list on
`[0, π]` and BaCSeL's over both signs from `2^-52.5` in magnitude.

Audit: `tools/tmd/tmd_expm1.c` recomputes every listed input with MPFR, and the `2^20` words on each
side of `±2^-53`, `±2^-52.5`, `-54·log 2`, the lower end and `1024·log 2`. The closest is
`0x1.274bbf1efb1a2p-10`, at `2^-112.06·|e^x - 1|`. The bound `2^-118` leaves six bits for inputs
the searches might have missed; the accurate paths compute `e^x - 1` within `2^-118·|e^x - 1|` and
need it.

    cc -O2 -o tmd_expm1 tools/tmd/tmd_expm1.c -lmpfr -lgmp -lpthread
    ./tmd_expm1 core-math/src/binary64/expm1/expm1.wc     # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def expm1B (x : ℝ) : ℝ := |Real.exp x - 1| / 2 ^ 118

/-- The statement of the axiom. -/
def Expm1TMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 54 ≤ |val x| → -(5267796835639522 / 2 ^ 47) < val x →
    val x < 1024 * Real.log 2 →
    Model.roundAt fmt (Real.exp (val x) - 1 - expm1B (val x)) =
      Model.roundAt fmt (Real.exp (val x) - 1 + expm1B (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_expm1.c`. -/
axiom expm1_tmd : Expm1TMD

end Mathri.TMD
