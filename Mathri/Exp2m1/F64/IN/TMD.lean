/-
The one axiom of `mathri_exp2m1_in`: the strict table-maker's dilemma of binary64 `2^x - 1`.

For a finite binary64 `x` with `-54 < x < 1024` that is not an integer, no finite binary64 lies
within `2^-118·|2^x - 1|` of `2^x - 1`: the bound of `Mathri.TMD.exp2m1_tmd`, with binary64
numbers in place of the midpoints. At the integers the program needs no axiom: `2^n - 1` is a
binary64 for `-53 ≤ n ≤ 53`, and lies strictly between `2^n - 2^(n-53)` and `2^n` for
`54 ≤ n ≤ 1023` (within `2^-n·|2^n - 1|` of `2^n`, so no bound would hold there). From `-54` down
`2^x - 1` lies strictly between `-1` and `-1 + 2^-53`, from `1024` up above the largest finite
binary64.

As `exp2m1_tmd`, it is not decided here. It rests on the published searches for hard-to-round
cases of binary64 `exp2m1`, whose results CORE-MATH lists in `src/binary64/exp2m1/exp2m1.wc`
(https://gitlab.inria.fr/core-math/core-math), for every rounding mode, so near binary64 numbers
as well as midpoints: BaCSeL's worst cases with a subnormal result, those of `[2^-1022, 2^-1021)`
(the same, scaled, in every binade up to `2^-106`), and those of `-54 ≤ x ≤ 1024`, `|x| ≥ 2^-106`,
each with at least 43 identical bits after the round bit.

Audit: `tools/tmd/tmd_exp2m1.c in` recomputes with MPFR every listed input with both signs, the inputs
of `[2^-1022, 2^-1021)` scaled into every binade up to `2^-106`, and the `2^18` words on each side
of the thresholds of the programs (`±2^-1021`, `±2^-128`, `±2^-106`, `±2^-53`, `±1/16`, `±23/256`,
`709`, `1024`) and of every integer from `-54` to `54`, the integers left out: of 66740826 inputs
the closest is `-0x1.0317abf72cb8p-31`, at `2^-111.27·|2^x - 1|`.

    cc -O2 -o tmd_exp2m1 tools/tmd/tmd_exp2m1.c -lmpfr -lgmp -lpthread
    ./tmd_exp2m1 in core-math/src/binary64/exp2m1/exp2m1.wc   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of the axiom. -/
def Exp2m1InTMD : Prop :=
  ∀ x : Binary64, Fin64 x → -54 < val x → val x < 1024 → (∀ n : ℤ, val x ≠ n) →
    ∀ y : Binary64, Fin64 y → |(2 : ℝ) ^ val x - 1| / 2 ^ 118 < |val y - ((2 : ℝ) ^ val x - 1)|

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp2m1.c in`. -/
axiom exp2m1_in_tmd : Exp2m1InTMD

end Mathri.TMD
