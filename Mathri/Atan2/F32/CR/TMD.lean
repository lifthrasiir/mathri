/-
The axiom of the correctly rounded binary32 `atan2`: the table-maker's dilemma, decided for every
pair of finite nonzero binary32 `y`, `x` outside the tiny range (`x > 0`, `|y/x| < 2^-27`, proved
apart in `Mathri.Atan2.F32.Tiny`) by `tools/tmd/tmd_atan2f.c` with continued fractions and MPFR.

Up to a common power of two, `|y/x| = (Y/X)·2^d` with integers `2^23 ≤ Y, X < 2^24`. For each
rounding boundary `m` (a midpoint of consecutive positive binary32) of `2^-27 - 2^-52 ≤ m < π`, a
ratio within `2^-80·m` of `tan m` (of `|tan m|` for `x < 0`) has `Y/X` within `2^-51` of it (scaled
to `[1/2, 2)`), below `1/(2X²)`, so by Legendre's theorem it is a convergent of that number; the
tool checks them all. It found two, both at `2^-89.15·m`:

    y/x = 12582915/8388611·2^-22   (atan2 ≈ the midpoint above 0x34bfffff)
    y/x = 12582909/16777210·2^-21  (atan2 ≈ the midpoint above 0x34c00002)

(`z - z³/3` for `z` near `1.5·2^-22`). Every other `atan2(y, x)` outside the tiny range is at least
`2^-80·m` from every boundary, so `2^-90·|atan2(y, x)|` is below the distance in every case.

Audit:

    cc -O2 -o tmd_atan2f tools/tmd/tmd_atan2f.c -lmpfr -lgmp -lpthread
    ./tmd_atan2f 80

prints the two ratios and the summary `# midpoints 0x31ffffff..0x40490fda, T = 2^-80: 2 hard
ratio(s), 6775437789 candidates, closest 2^-89.15, max 2δ' = 2^-51.53 (Legendre needs <= 2^-49)`
(about 2 hours on 10 cores of an Apple M4).
-/
module

public import Mathri.F32.Ops
public import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange Mathri.Real

/-- **The axiom of `atan2f`**: outside the tiny range, `atan2(y, x)` rounds as everything within
`2^-90·|atan2(y, x)|` of it. -/
axiom atan2f_tmd : ∀ y x : Binary32, Fin32 y → Fin32 x → val y ≠ 0 → val x ≠ 0 →
  (0 < val x → 1 / 2 ^ 27 ≤ |val y| / |val x|) →
  Model.roundAt fmt (atan2R (val y) (val x) - |atan2R (val y) (val x)| / 2 ^ 90) =
    Model.roundAt fmt (atan2R (val y) (val x) + |atan2R (val y) (val x)| / 2 ^ 90)

end Mathri.TMD
