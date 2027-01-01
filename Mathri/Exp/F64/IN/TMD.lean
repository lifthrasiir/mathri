/-
The one axiom of `mathri_exp_in`: the strict table-maker's dilemma of binary64 `exp`.

For a finite binary64 `x` with `-1074·log 2 ≤ x < 1024·log 2` and `|x| ≥ 2^-53`, no finite binary64
lies within `expInB x` of `e^x`, on the subnormal grid included: `2^-118·e^x` from `|x| ≥ 2^-38` up,
the bound `expB` of the axiom `Mathri.TMD.exp_tmd` of `mathri_exp_cr`, with binary64 numbers in
place of the midpoints between them; and `2^-160·e^x` for `2^-53 ≤ |x| < 2^-38`. There
`e^x = 1 + x + x²/2 + …` comes much closer to the binary64 numbers next to `1` (in families of `x`
near `±2^-k`) than elsewhere, and the program decides the side with a Taylor polynomial of error
below `2^-164` instead of the accurate path. Below `2^-53` the side is that of `x`, and no input
needs the axiom; `e^x` is no binary64 for any other input (Lindemann). Outside the range the result
is beyond the finite binary64 values or below the smallest positive one.

As `exp_tmd`, it is not decided here. It rests on the same published searches for hard-to-round
cases of binary64 `exp`, whose results CORE-MATH lists in `src/binary64/exp/exp.wc`
(https://gitlab.inria.fr/core-math/core-math). These searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes (BaCSeL's `-rnd_mode all`, `doc/bacsel.txt`), in every
binade of `x`; the list holds the families near `±2^-k` down to `2^-53`.

Audit: `tools/tmd/tmd_exp.c in` recomputes every listed input with MPFR, the `2^21` inputs around each
of the crossings of `e^x` with `1 + 2^-52` and `1 - 2^-53`, and the `2^17` around each `±2^k`,
`-53 ≤ k ≤ -38`, and around both ends of the range. From `2^-38` up the closest is
`-0x1.0000000002p-38`, at `2^-115.58·e^x`; below, `0x1.fffffffffffffp-53`, at `2^-157.58·e^x`. Each
bound leaves two bits for inputs the searches might have missed.

    cc -O2 -o tmd_exp tools/tmd/tmd_exp.c -lmpfr -lgmp
    ./tmd_exp in core-math/src/binary64/exp/exp.wc   # prints OK and exits with 0
-/
module

public import Mathri.Exp.F64.CR.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval around `e^x` that the axiom says holds no binary64. -/
noncomputable def expInB (x : ℝ) : ℝ :=
  if |x| < 1 / 2 ^ 38 then Real.exp x / 2 ^ 160 else Real.exp x / 2 ^ 118

/-- The statement of the axiom. -/
def ExpInTMD : Prop :=
  ∀ x : Binary64, Fin64 x → -1074 * Real.log 2 ≤ val x → val x < 1024 * Real.log 2 →
    1 / 2 ^ 53 ≤ |val x| →
    ∀ y : Binary64, Fin64 y → expInB (val x) < |val y - Real.exp (val x)|

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp.c in`. -/
axiom exp_in_tmd : ExpInTMD

end Mathri.TMD
