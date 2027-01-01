/-
The one axiom of the correctly rounded binary64 `asinh`: the table-maker's dilemma.

For a finite binary64 `x` with `|x| ≥ 2^-26`, every real within `2^-118·|asinh x|` of `asinh x`
rounds to nearest the same way as `asinh x`. Inputs below `2^-26` in magnitude need no axiom
(`asinh x` rounds to `x` there, `Mathri.Asinh.asCR_tiny`), and `±∞`, NaN are special.

As the axioms of `log` and `exp`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `asinh`, whose results CORE-MATH lists in
`src/binary64/asinh/asinh.wc` (https://gitlab.inria.fr/core-math/core-math).

Audit: `tools/tmd/tmd_hyp64.c` recomputes every listed input with MPFR, and the `2^20` inputs around
`2^-26`, `1` and `2^25`, both signs. The closest is `0x1.fd15daa6ce332p+731`, at
`2^-115.02·|asinh x|`. The bound `2^-118` leaves three bits for inputs the searches might have
missed.

    cc -O2 -o tmd_hyp64 tools/tmd/tmd_hyp64.c -lmpfr -lgmp
    ./tmd_hyp64 asinh core-math/src/binary64/asinh/asinh.wc 118    # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def asinhB (x : ℝ) : ℝ := |Real.arsinh x| / 2 ^ 118

/-- The statement of the axiom. -/
def AsinhTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| →
    Model.roundAt fmt (Real.arsinh (val x) - asinhB (val x)) =
      Model.roundAt fmt (Real.arsinh (val x) + asinhB (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_hyp64.c`. -/
axiom asinh_tmd : AsinhTMD

end Mathri.TMD
