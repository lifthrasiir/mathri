/-
The one axiom of the correctly rounded binary64 `log2p1`: the table-maker's dilemma.

For a finite binary64 `x > -1`, every real within `2^-118·|log2(1 + x)|` of `log2(1 + x)` rounds to
nearest the same way as `log2(1 + x)`. The other inputs give `-∞` or NaN and need no axiom. At
`x = 2^n - 1` (`0` among them) `log2(1 + x)` is an integer, a binary64 number, and the statement
holds trivially.

As the axioms of `log2` and `exp2`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `log2p1`, whose results CORE-MATH lists in
`src/binary64/log2p1/log2p1.wc` (https://gitlab.inria.fr/core-math/core-math). Unlike `log2`,
`log2p1(x0·2^e)` is no function of `log2p1 x0` and `e`: the list holds the inputs themselves.

Audit: `tools/tmd/tmd_log2p1.c` recomputes every listed input and its two neighbours with MPFR, and the
`2^17` inputs on each side of `0`, of `-1/2` and of `±2^-1022`, and the `2^13` on each side of
every `2^n - 1` for `n` in `[-53, 54]`: 6,509,888 inputs. The closest is `-0x1.005fba61a5614p-85`, at
`2^-114.60·|log2(1 + x)|`. The bound `2^-118` leaves three bits for inputs the searches might have
missed.

    cc -O2 -o tmd_log2p1 tools/tmd/tmd_log2p1.c -lmpfr -lgmp
    ./tmd_log2p1 core-math/src/binary64/log2p1/log2p1.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops
public import Mathri.Log2p1.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 Mathri.Log2p1 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def log2p1B (x : ℝ) : ℝ := |log2p1R x| / 2 ^ 118

/-- The statement of the axiom. -/
def Log2p1TMD : Prop :=
  ∀ x : Binary64, Fin64 x → -1 < val x →
    Model.roundAt fmt (log2p1R (val x) - log2p1B (val x)) =
      Model.roundAt fmt (log2p1R (val x) + log2p1B (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_log2p1.c`. -/
axiom log2p1_tmd : Log2p1TMD

end Mathri.TMD
