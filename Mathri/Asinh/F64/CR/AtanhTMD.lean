/-
The one axiom of the correctly rounded binary64 `atanh`: the table-maker's dilemma.

For a finite binary64 `x` with `2^-27 ≤ |x| < 1`, every real within `2^-118·|artanh x|` of
`artanh x` rounds to nearest the same way as `artanh x`. Inputs below `2^-27` in magnitude need no
axiom (`artanh x` rounds to `x` there, `Mathri.Asinh.atCR_tiny`), and `±1`, `|x| > 1`, `±∞`, NaN
are special.

As the axioms of `log` and `exp`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `atanh`, whose results CORE-MATH lists in
`src/binary64/atanh/atanh.wc` (https://gitlab.inria.fr/core-math/core-math).

Audit: `tools/tmd/tmd_hyp64.c` recomputes every listed input with MPFR, and the `2^20` inputs around
`2^-26`, `1/2` and below `1`, both signs. The closest is `0x1.447027c857b99p-12`, at
`2^-109.20·|artanh x|`. On `[2^-27, 2^-26)`, which the tool skips, `0 < artanh x - x < ulp(x)`, so
the only boundary is `x + ulp(x)/2`, and `artanh x - x` grows by at least `2^-133` per binary64
step: only the input nearest the root `x₀ ≈ 0x1.d12ed0af1a27fp-27` of `artanh x - x = 2^-80` can
come within `2^-144`; MPFR puts it at `2^-106.66·|artanh x|`. The bound `2^-118` leaves eight bits
for inputs the searches might have missed.

    cc -O2 -o tmd_hyp64 tools/tmd/tmd_hyp64.c -lmpfr -lgmp
    ./tmd_hyp64 atanh core-math/src/binary64/atanh/atanh.wc 118    # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def atanhB (x : ℝ) : ℝ := |Real.artanh x| / 2 ^ 118

/-- The statement of the axiom. -/
def AtanhTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 1 →
    Model.roundAt fmt (Real.artanh (val x) - atanhB (val x)) =
      Model.roundAt fmt (Real.artanh (val x) + atanhB (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_hyp64.c`. -/
axiom atanh_tmd : AtanhTMD

end Mathri.TMD
