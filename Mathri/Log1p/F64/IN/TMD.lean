/-
The two axioms of `mathri_log1p_in`: the strict table-maker's dilemma of binary64 `log1p`.

* `log1p_in_tmd`: for a finite binary64 `x > -1` with `|x| ≥ 2^-26`, no finite binary64 lies within
  `2^-119·|log(1 + x)|` of `log(1 + x)`;
* `log1p_in_tmd_small`: the same for `2^-54 ≤ |x| < 2^-26`, within `2^-155·|log(1 + x)|`.

These are the axioms `Mathri.TMD.log1p_tmd` and `log1p_tmd_small` of `mathri_log1p_cr` with binary64
numbers in place of the midpoints between them. Below `2^-54` the program needs no axiom: there
`log(1 + x)` lies strictly between `x` and the binary64 below it.

As those, they are not decided here. They rest on the published searches for hard-to-round cases of
binary64 `log1p`, whose results CORE-MATH lists in `src/binary64/log1p/log1p.wc`
(https://gitlab.inria.fr/core-math/core-math); these searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes.

Audit: `tools/tmd/tmd_log1p64.c in` recomputes every listed input with MPFR, both signs, and the `2^20`
inputs on each side of `±2^-54`, `±2^-26`, `±1`, `±2^53`, and above `-1`. For `|x| ≥ 2^-26` the
closest is `0x1.62a88613629b6p+678`, at `2^-118.03·|log1p x|` (`log1p x ≈ log x` there: the
closest case of `log_in`): the bound `2^-119` is what the accurate paths reach
(`2^-120 + 2^-180`). For `2^-54 ≤ |x| < 2^-26` the closest is `-0x1.7fffffffffffap-49`, at
`2^-150.42·|log1p x|`: the bound `2^-155` leaves four bits over the series' `2^-161`.

    cc -O2 -o tmd_log1p64 tools/tmd/tmd_log1p64.c -lmpfr -lgmp
    ./tmd_log1p64 in core-math/src/binary64/log1p/log1p.wc 119 155   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

/-- The statement of the axiom for `|x| ≥ 2^-26`. -/
def Log1pInTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → -1 < val x →
    ∀ y : Binary64, Fin64 y →
      |Real.log (1 + val x)| / 2 ^ 119 < |val y - Real.log (1 + val x)|

/-- **The axiom for `|x| ≥ 2^-26`**, checked by `tools/tmd/tmd_log1p64.c in`. -/
axiom log1p_in_tmd : Log1pInTMD

/-- The statement of the axiom for `2^-54 ≤ |x| < 2^-26`. -/
def Log1pInTMDSmall : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 54 ≤ |val x| → |val x| < 1 / 2 ^ 26 →
    ∀ y : Binary64, Fin64 y →
      |Real.log (1 + val x)| / 2 ^ 155 < |val y - Real.log (1 + val x)|

/-- **The axiom for `2^-54 ≤ |x| < 2^-26`**, checked by `tools/tmd/tmd_log1p64.c in`. -/
axiom log1p_in_tmd_small : Log1pInTMDSmall

end Mathri.TMD
