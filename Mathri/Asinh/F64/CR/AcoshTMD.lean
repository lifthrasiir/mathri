/-
The one axiom of the correctly rounded binary64 `acosh`: the table-maker's dilemma.

For a finite binary64 `x > 1`, every real within `2^-118·acosh x` of `acosh x` rounds to nearest the
same way as `acosh x`. `x = 1` needs no axiom (`acosh 1 = 0`), and `+∞`, NaN and inputs below `1` are
special.

As the axiom of `asinh`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `acosh`, whose results CORE-MATH lists in
`src/binary64/acosh/acosh.wc` (https://gitlab.inria.fr/core-math/core-math).

Audit: `tools/tmd/tmd_hyp64.c` recomputes every listed input with MPFR, and the `2^20` inputs above `1`
and around `2^25`. The closest is `0x1.fd15daa6ce332p+731`, at `2^-115.02·acosh x`. The bound
`2^-118` leaves three bits for inputs the searches might have missed.

    cc -O2 -o tmd_hyp64 tools/tmd/tmd_hyp64.c -lmpfr -lgmp
    ./tmd_hyp64 acosh core-math/src/binary64/acosh/acosh.wc 118    # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def acoshB (x : ℝ) : ℝ := Real.arcosh x / 2 ^ 118

/-- The statement of the axiom. -/
def AcoshTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 < val x →
    Model.roundAt fmt (Real.arcosh (val x) - acoshB (val x)) =
      Model.roundAt fmt (Real.arcosh (val x) + acoshB (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_hyp64.c`. -/
axiom acosh_tmd : AcoshTMD

end Mathri.TMD
