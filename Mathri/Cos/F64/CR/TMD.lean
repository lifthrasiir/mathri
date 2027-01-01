/-
The one axiom of the correctly rounded binary64 `cos`: the table-maker's dilemma.

For a finite binary64 `x ≥ 2^-27`, every real within `2^-120·|cos x|` of `cos x` rounds to
nearest the same way as `cos x`. Negative inputs follow by evenness, and inputs below `2^-27` need
no axiom (`cos x` rounds to `1` there).

As the axiom of `sin` (`Mathri.TMD.sin_tmd`), it is not decided here. It rests on the published
search for hard-to-round cases of binary64 `cos` (V. Lefèvre, T. Ly, P. Zimmermann, "Computing
hard-to-round cases of sin, cos, tan in double precision", ARITH 2026, and earlier work), whose
results CORE-MATH lists in `src/binary64/cos/cos.wc` (https://gitlab.inria.fr/core-math/core-math).
That file claims to hold every input from `2^-27` on whose `cos` has at least 43 to 54 identical
bits after the round bit, depending on the range, i.e. every input closer than about
`2^-97·|cos x|` to a rounding boundary.

Audit: `tools/tmd/tmd_cos.c` recomputes every listed input with MPFR. The closest to a midpoint is
`0x1.b7fe89bf86037p+917`, at `2^-115.75·|cos x|`; three inputs come within `2^-114`, none within
`2^-116`. The bound `2^-120` leaves four bits for inputs the search might have missed.

    cc -O2 -o tmd_cos tools/tmd/tmd_cos.c -lmpfr -lgmp
    ./tmd_cos core-math/src/binary64/cos/cos.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Formats.Flocq

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def cosB (x : ℝ) : ℝ := |Real.cos x| / 2 ^ 120

/-- The statement of the axiom. -/
def CosTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ val x →
    Model.roundAt fmt (Real.cos (val x) - cosB (val x)) =
      Model.roundAt fmt (Real.cos (val x) + cosB (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_cos.c`. -/
axiom cos_tmd : CosTMD

end Mathri.TMD
