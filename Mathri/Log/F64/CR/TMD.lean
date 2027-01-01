/-
The one axiom of the correctly rounded binary64 `log`: the table-maker's dilemma.

For a finite binary64 `x > 0`, every real within `2^-119·|log x|` of `log x` rounds to nearest the
same way as `log x`. The other inputs give `-∞`, `+∞` or NaN and need no axiom. At `x = 1`,
`log x = 0` and the statement holds trivially.

As the axioms of `sin` and `log2`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `log`, whose results CORE-MATH lists in `src/binary64/log/log.wc`
(https://gitlab.inria.fr/core-math/core-math) as inputs.

Audit: `tools/tmd/tmd_log.c` recomputes every listed input with MPFR, and the `2^21` inputs around `1`
and around `2^-1022`. The closest is `0x1.fd15daa6ce332p+732`, at `2^-115.02·|log x|`. The bound
`2^-119` leaves four bits for inputs the searches might have missed.

    cc -O2 -o tmd_log tools/tmd/tmd_log.c -lmpfr -lgmp
    ./tmd_log core-math/src/binary64/log/log.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def logB (x : ℝ) : ℝ := |Real.log x| / 2 ^ 119

/-- The statement of the axiom. -/
def LogTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x →
    Model.roundAt fmt (Real.log (val x) - logB (val x)) =
      Model.roundAt fmt (Real.log (val x) + logB (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_log.c`. -/
axiom log_tmd : LogTMD

end Mathri.TMD
