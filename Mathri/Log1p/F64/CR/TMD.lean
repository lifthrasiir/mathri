/-
The two axioms of the correctly rounded binary64 `log1p`: the table-maker's dilemma.

* `log1p_tmd`: for a finite binary64 `x > -1` with `|x| ≥ 2^-26`, every real within
  `2^-118·|log(1 + x)|` of `log(1 + x)` rounds to nearest the same way as `log(1 + x)`.
* `log1p_tmd_small`: the same for `2^-54 ≤ |x| < 2^-26`, within `2^-160·|log(1 + x)|`.

Inputs below `2^-54` in magnitude need no axiom (`log(1 + x)` rounds to `x` there), and `-1`, `x < -1`,
`±∞`, NaN are special.

As the axioms of `log` and `exp`, they are not decided here. They rest on the published searches
for hard-to-round cases of binary64 `log1p`, whose results CORE-MATH lists in
`src/binary64/log1p/log1p.wc` (https://gitlab.inria.fr/core-math/core-math).

Audit: `tools/tmd/tmd_log1p64.c` recomputes every listed input with MPFR, both signs, and the `2^20`
inputs on each side of `±2^-54`, `±2^-26`, `±1`, `±2^53`, and above `-1`. The closest for
`|x| ≥ 2^-26` is `0x1.fd15daa6ce332p+732`, at `2^-115.02·|log1p x|` (`log1p x ≈ log x` there:
the hard case of `asinh` at half that input): the bound `2^-118` leaves three bits for inputs the
searches might have missed. For `2^-54 ≤ |x| < 2^-26` the closest is `0x1.8000000000003p-50`, at
`2^-153.42·|log1p x|`: the bound `2^-160` leaves six bits.

    cc -O2 -o tmd_log1p64 tools/tmd/tmd_log1p64.c -lmpfr -lgmp
    ./tmd_log1p64 core-math/src/binary64/log1p/log1p.wc 118 160    # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way, for `|x| ≥ 2^-26`. -/
noncomputable def log1pB (x : ℝ) : ℝ := |Real.log (1 + x)| / 2 ^ 118

/-- The statement of the axiom for `|x| ≥ 2^-26`. -/
def Log1pTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → -1 < val x →
    Model.roundAt fmt (Real.log (1 + val x) - log1pB (val x)) =
      Model.roundAt fmt (Real.log (1 + val x) + log1pB (val x))

/-- **The axiom for `|x| ≥ 2^-26`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_log1p64.c`. -/
axiom log1p_tmd : Log1pTMD

/-- The half-width of the interval that the axiom says rounds one way, for `2^-54 ≤ |x| < 2^-26`. -/
noncomputable def log1pBs (x : ℝ) : ℝ := |Real.log (1 + x)| / 2 ^ 160

/-- The statement of the axiom for `2^-54 ≤ |x| < 2^-26`. -/
def Log1pTMDSmall : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 54 ≤ |val x| → |val x| < 1 / 2 ^ 26 →
    Model.roundAt fmt (Real.log (1 + val x) - log1pBs (val x)) =
      Model.roundAt fmt (Real.log (1 + val x) + log1pBs (val x))

/-- **The axiom for `2^-54 ≤ |x| < 2^-26`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_log1p64.c`. -/
axiom log1p_tmd_small : Log1pTMDSmall

end Mathri.TMD
