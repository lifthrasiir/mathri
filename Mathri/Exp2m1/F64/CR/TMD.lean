/-
The one axiom of the correctly rounded binary64 `exp2m1`: the table-maker's dilemma.

For a finite binary64 `x` with `-54 < x < 1024` and `x ≠ 54`, every real within
`2^-118·|2^x - 1|` of `2^x - 1` rounds to nearest the same way as `2^x - 1`. At `x = 54`,
`2^54 - 1` is itself a midpoint (the program returns its rounding to even, `2^54`, exactly); at
the other integers from `-53` to `53`, `2^x - 1` is a binary64. From `-54` down the result is `-1`
(`2^x - 1` lies within `2^-54` of `-1`, a tie at `-54`), and from `1024` up `+∞`.

It is not decided here. It rests on the published searches for hard-to-round cases of binary64
`exp2m1`, whose results CORE-MATH lists in `src/binary64/exp2m1/exp2m1.wc`
(https://gitlab.inria.fr/core-math/core-math): BaCSeL's worst cases with a subnormal result, on
`[2^-1022, 2^-1021)` (checked by CORE-MATH to be, scaled, those of every binade up to `2^-106`),
and on `-54 ≤ x ≤ 1024`, `|x| ≥ 2^-106`, each with at least 43 identical bits after the round bit.

Audit: `tools/tmd/tmd_exp2m1.c` recomputes with MPFR every listed input with both signs, the inputs on
`[2^-1022, 2^-1021)` scaled into every binade up to `2^-106`, and the `2^18` words on each side of
the thresholds of the program and of every integer from `-54` to `54`: of 65693498 inputs the
closest is `0x1.3a6de04d8d384p-22`, at `2^-112.69·|2^x - 1|`. The bound `2^-118` leaves five bits
for inputs the searches might have missed; the accurate paths compute `2^x - 1` within
`2^-118·|2^x - 1|` and need it.

    cc -O2 -o tmd_exp2m1 tools/tmd/tmd_exp2m1.c -lmpfr -lgmp -lpthread
    ./tmd_exp2m1 core-math/src/binary64/exp2m1/exp2m1.wc     # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def exp2m1B (x : ℝ) : ℝ := |(2 : ℝ) ^ x - 1| / 2 ^ 118

/-- The statement of the axiom. -/
def Exp2m1TMD : Prop :=
  ∀ x : Binary64, Fin64 x → -54 < val x → val x < 1024 → val x ≠ 54 →
    Model.roundAt fmt ((2 : ℝ) ^ val x - 1 - exp2m1B (val x)) =
      Model.roundAt fmt ((2 : ℝ) ^ val x - 1 + exp2m1B (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp2m1.c`. -/
axiom exp2m1_tmd : Exp2m1TMD

end Mathri.TMD
