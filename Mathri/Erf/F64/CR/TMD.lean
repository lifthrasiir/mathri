/-
The axiom of the correctly rounded binary64 `erf`: the table-maker's dilemma.

For a finite binary64 `x` with `0 < |x| < 6`, no point of the grid of binary64 values and midpoints
(`Mathri.F64.g54`) lies within `2^-119·|erf x|` of `|erf x|`. Every real that close to `erf x` then
rounds as `erf x` in every mode: the accurate path of `erf_cr` decides the cell of the grid
holding `erf x`, and fails (`Mathri.IR.Exp.fail`) rather than answer where it cannot, so an input
against the axiom would stop the run, never give a wrong result. The axiom is used only to prove
that no run fails.

The axiom is not decided here. It rests on the published searches for hard-to-round cases, whose
results CORE-MATH lists in `src/binary64/erf/erf.wc` (https://gitlab.inria.fr/core-math/core-math):
BaCSeL's inputs with at least 43 identical bits after the round bit, for midpoints and binary64
numbers, which hold every input within about `2^-95·|erf x|` of a point of the grid, for
`2^-61 ≤ |x| < 0x1.7afb48dc96627p+2` and for the subnormals. Below `2^-61`, `erf x` is `2x/√π` up
to a relative `x²/3 < 2^-123`, so the hard cases of the binades the list skips are those of
`[2^-61, 2^-60)` scaled, as its header says; the audit evaluates these in every skipped binade.

Audit: `tools/tmd/tmd_erf64.c` recomputes with MPFR at 640 bits every listed input, both signs, the
scaled inputs of the skipped binades, the 16 least subnormals and the `2^14` inputs around each end
of the programs' branches. The closest are `0x1.51f3182edb17ap-36`, at `2^-114.22·|erf x|` from a
midpoint, and `0x1.8430fefa15ceap-54`, at `2^-110.78·|erf x|` from a binary64. The bound leaves
4.8 bits for inputs the searches might have missed.

    cc -O2 -o tmd_erf64 tools/tmd/tmd_erf64.c -lmpfr -lgmp
    ./tmd_erf64 core-math/src/binary64/erf/erf.wc       # prints OK and exits with 0
-/
module

public import Mathri.F64.Cell
public import Mathri.F64.Ops
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

/-- The statement of the axiom. -/
def ErfTMD : Prop :=
  ∀ x : Binary64, Fin64 x → val x ≠ 0 → |val x| < 6 →
    ∀ n : ℕ, |FloatLib.Numerics.erf (val x)| / 2 ^ 119 < abs (g54 n - |FloatLib.Numerics.erf (val x)|)

/-- **The axiom of `erf`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_erf64.c`. -/
axiom erf_tmd : ErfTMD

end Mathri.TMD
