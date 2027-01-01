/-
The one axiom of the correctly rounded binary64 `sin`: the table-maker's dilemma.

For a finite binary64 `x ≥ 2^-26`, every real within `2^-120·|sin x|` of `sin x` rounds to
nearest the same way as `sin x`. Negative inputs follow by oddness, and inputs below `2^-26` need
no axiom (`sin x` rounds to `x` there).

Unlike the binary32 axiom (`Mathri.TMD.sinf_tmd`), this one is not decided here: the 2^63
binary64 inputs are out of reach. It rests on the published search for hard-to-round cases of
binary64 `sin` (V. Lefèvre, T. Ly, P. Zimmermann, "Computing hard-to-round cases of sin, cos, tan
in double precision", ARITH 2026, and earlier work), whose results CORE-MATH lists in
`src/binary64/sin/sin.wc` (https://gitlab.inria.fr/core-math/core-math). That file claims to hold
every input whose `sin` has at least 39 to 46 identical bits after the round bit, depending on the
range, i.e. every input closer than about `2^-97·|sin x|` to a rounding boundary.

Audit: `tools/tmd/tmd_sin.c` recomputes every listed input with MPFR. The closest to a midpoint is
`0x1.0f7e6eb1548f6p+551`, at `2^-114.83·|sin x|`; five inputs come within `2^-114`, none within
`2^-116`. The bound `2^-120` leaves five bits for inputs the search might have missed.

    cc -O2 -o tmd_sin tools/tmd/tmd_sin.c -lmpfr -lgmp
    ./tmd_sin core-math/src/binary64/sin/sin.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Formats.Flocq

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def sinB (x : ℝ) : ℝ := |Real.sin x| / 2 ^ 120

/-- The statement of the axiom. -/
def SinTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ val x →
    Model.roundAt fmt (Real.sin (val x) - sinB (val x)) =
      Model.roundAt fmt (Real.sin (val x) + sinB (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_sin.c`. -/
axiom sin_tmd : SinTMD

end Mathri.TMD
