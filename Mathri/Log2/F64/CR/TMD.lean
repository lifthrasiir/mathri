/-
The one axiom of the correctly rounded binary64 `log2`: the table-maker's dilemma.

For a finite binary64 `x > 0`, every real within `2^-114·|log2 x|` of `log2 x` rounds to nearest the
same way as `log2 x`. The other inputs give `-∞`, `+∞` or NaN and need no axiom. At powers of two
`log2 x` is an integer, a binary64 number, and the statement holds trivially.

As the axioms of `sin` and `exp2`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `log2`, whose results CORE-MATH lists in
`src/binary64/log2/log2.wc` (https://gitlab.inria.fr/core-math/core-math) as significands: each
`x0·2^e` is listed with `x0`, since `log2(x0·2^e) = log2 x0 + e`.

Audit: `tools/tmd/tmd_log2.c` recomputes every listed significand at every exponent with MPFR, and the
`2^21` inputs around `1` and around `2^-1022`. The closest is `0x1.1ba39ff28e3eap-8`, at
`2^-108.75·|log2 x|`. The bound `2^-114` leaves five bits for inputs the searches might have missed.

    cc -O2 -o tmd_log2 tools/tmd/tmd_log2.c -lmpfr -lgmp
    ./tmd_log2 core-math/src/binary64/log2/log2.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def log2B (x : ℝ) : ℝ := |Real.logb 2 x| / 2 ^ 114

/-- The statement of the axiom. -/
def Log2TMD : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x →
    Model.roundAt fmt (Real.logb 2 (val x) - log2B (val x)) =
      Model.roundAt fmt (Real.logb 2 (val x) + log2B (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_log2.c`. -/
axiom log2_tmd : Log2TMD

end Mathri.TMD
