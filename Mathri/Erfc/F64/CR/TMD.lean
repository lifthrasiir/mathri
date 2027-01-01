/-
The axiom of the correctly rounded binary64 `erfc`: the table-maker's dilemma.

For a finite binary64 `x` with `2^-55 ≤ |x|` and `-6 ≤ x ≤ 27.5`, no point of the grid of binary64
values and midpoints (`Mathri.F64.g54`) lies within `2^-116·erfc x` of `erfc x`. Every real that
close to `erfc x` then rounds as `erfc x` in every mode: the accurate path of `erfc_cr` decides the
cell of the grid holding `erfc x`, and fails (`Mathri.IR.Exp.fail`) rather than answer where it
cannot, so an input against the axiom would stop the run, never give a wrong result. The axiom is
used only to prove that no run fails.

The axiom is not decided here. It rests on the published searches for hard-to-round cases, whose
results CORE-MATH lists in `src/binary64/erfc/erfc.wc` (https://gitlab.inria.fr/core-math/core-math):
BaCSeL's inputs with at least 43 identical bits after the round bit, for midpoints and binary64
numbers, which hold every input within about `2^-95·erfc x` of a point of the grid (for a subnormal
`erfc x`, about `2^-1118` absolutely, far more than `2^-1022-116`), for
`0x1.c5bf891b4ef6ap-55 ≤ x ≤ 0x1.b39dc41e48bfdp+4` and
`-0x1.7744f8f74e94bp+2 ≤ x ≤ -0x1.c5bf891b4ef6ap-54`. In the rest of the domain no point of the grid
comes close: near `0`, `erfc x = 1 ∓ d` with `d ≈ 2|x|/√π` between `2^-54.9` and the first listed
input, where the midpoint `1 - 2^-54` (`1 + 2^-53`) is reached; below the negative list `erfc x`
is within `2^-53.9` of `2` and the midpoint `2 - 2^-53` recedes; past the positive list
`erfc x < 2^-1075` decreases (`tools/tmd/tmd_erfc64.c` states each argument).

Audit: `tools/tmd/tmd_erfc64.c` recomputes with MPFR at 640 bits every listed input and the `2^14`
inputs on each side of the ends of the domain, of the list and of the program's branches. The
closest are `0x1.32cf39dceda5ap-16`, at `2^-112.93·erfc x` from a midpoint, and
`0x1.0ca37ce17afa6p+1`, at `2^-111.10·erfc x` from a binary64. The bound leaves 4.9 bits for inputs
the searches might have missed.

    cc -O2 -o tmd_erfc64 tools/tmd/tmd_erfc64.c -lmpfr -lgmp
    ./tmd_erfc64 core-math/src/binary64/erfc/erfc.wc       # prints OK and exits with 0
-/
module

public import Mathri.F64.Cell
public import Mathri.F64.Ops
public import FloatLib.Numerics.SpecialFunctions.Erf

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

/-- The statement of the axiom. -/
def ErfcTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 55 ≤ |val x| → -6 ≤ val x → val x ≤ 55 / 2 →
    ∀ n : ℕ, FloatLib.Numerics.erfc (val x) / 2 ^ 116 <
      abs (g54 n - FloatLib.Numerics.erfc (val x))

/-- **The axiom of `erfc`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_erfc64.c`. -/
axiom erfc_tmd : ErfcTMD

end Mathri.TMD
