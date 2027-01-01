/-
The axiom of the correctly rounded binary32 `atan2pi` (`atan2pi(y, x) = atan2(y, x)/π`): the
table-maker's dilemma on the 25-bit grid (binary32's values and their midpoints,
`Mathri.F32.g25`), for every rounding mode at once. It was decided exhaustively over every pair of
finite binary32 by `tools/tmd/tmd_atan2pif.c`, the continued-fraction search of `tools/tmd/tmd_atan2f.c`
(`Mathri.TMD.atan2f_tmd`) applied to `atan2(y, x)/π`.

`atan2pi` is odd in `y`, so take `y > 0`. Up to a common power of two, `y/|x| = (Y/X)·2^d` with
integers `2^23 ≤ Y, X < 2^24`. The boundaries `m` are every point of the grid in `(0, 1)` but `1/2`:
every binary32 value and every midpoint between two consecutive ones, down to the subnormals.
`atan2pi(y, x) < 1`, so the points from `1` up are farther than `2^-24`. `1/2` and `1` are left
out because only `|x/y| → 0` approaches them, and the program must treat those ratios on its own.

For each `m`, `β = tan(π·m)` (`x > 0`, `m < 1/2`) or `tan(π·(1 - m))` (`x < 0`, `m > 1/2`), scaled
to `β' ∈ [1/2, 2)`. A pair within `2^-80·m` of `m` has `Y/X` within `δ'` of `β'`, with
`2δ' ≤ 2^-53 < 1/(2X²)`. By Legendre's theorem `Y/X` is then a convergent of `β'`, and the tool
checks every convergent with MPFR at 160 bits.

A double-precision filter (`|p·2^100 - q·B|/(q·2^100)·2^d/((1 + β²)·π·m) ≤ 2^-72`) sends
`66` candidates to MPFR out of `6.07·10^10` filtered. The only pairs within `2^-80·m` are the exact
ones, `y = |x|` (`1/4` for `x > 0`, `3/4` for `x < 0`).

Audit:

    cc -O2 -Wall -o tmd_atan2pif tools/tmd/tmd_atan2pif.c -lmpfr -lgmp -lpthread -lm
    TMD_THREADS=4 ./tmd_atan2pif 80

This prints the two exact ratios (`1 1 0 +1` at `0x3e800000`, `1 1 0 -1` at `0x3f400000`, distance
`0`) and the summary `# 0x00000000..0x3f800000, T = 2^-80: 2 hard ratio(s), 66 candidates, closest
2^-1000000000.00, max 2δ' = 2^-53.00 (Legendre needs <= 2^-49); 60675791947 filtered out`. It took
about 2 hours on 4 threads of an Apple M4. Splitting `[w0, w1]` into jobs gives the same union.
-/
module

public import Mathri.F32.Cell
public import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- **The axiom of `atan2pif`**: for finite `y > 0` and finite nonzero `x` with `y ≠ |x|`,
`atan2(y, x)/π` is more than `2^-80·atan2(y, x)/π` away from every point of the 25-bit grid but `1/2`
and `1`. -/
axiom atan2pif_tmd : ∀ y x : Binary32, Fin32 y → Fin32 x → 0 < val y → val x ≠ 0 → val y ≠ |val x| →
  ∀ n : ℕ, g25 n ≠ 1 / 2 → g25 n ≠ 1 →
    Mathri.Real.atan2R (val y) (val x) / Real.pi / 2 ^ 80 <
      |Mathri.Real.atan2R (val y) (val x) / Real.pi - g25 n|

end Mathri.TMD
