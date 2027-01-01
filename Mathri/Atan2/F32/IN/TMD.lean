/-
The axiom of `mathri_atan2f_in`: the strict table-maker's dilemma, decided for every pair of finite
nonzero binary32 `y`, `x` outside the tiny range (`x > 0`, `|y/x| < 2^-27`, proved apart in
`Mathri.Atan2.F32.IN.Tiny`) by `tools/tmd/tmd_atan2f.c v` with continued fractions and MPFR, as
`Mathri.TMD.atan2f_tmd` for the midpoints (`Mathri.Atan2.F32.CR.TMD`).

The boundaries are now the binary32 values `m` of `2^-27 ≤ m < π` (words `0x32000000` to
`0x40490fda`): a ratio with `atan2(y, x)` within `2^-80·m` of `m` has `Y/X` within `2^-51` of
`tan m`, so it is a convergent of it (Legendre's theorem), and the tool checks them all. It found
six (`z - z³/3` for `z` near `1.5·2^-21` and `1.5·2^-20`, `x > 0`):

    y/x = 6291459/4194307·2^-21               (atan2 ≈ 0x353ffffd = 0x1.7ffffap-21, 2^-85.15·m off)
    y/x = 6291453/8388602·2^-20               (atan2 ≈ 0x35400003 = 0x1.800006p-21, 2^-85.15·m off)
    y/x = 3145731/2097155·2^-20, = 3145731/4194310·2^-19   (≈ 0x35bffffa, 2^-81.15·m off)
    y/x = 3145725/2097149·2^-20, = 3145725/4194298·2^-19   (≈ 0x35c00006, 2^-81.15·m off)

So every binary32 lies more than `2^-86·|atan2(y, x)|` from `atan2(y, x)` (which is never a
binary32: `atan` of a nonzero rational is transcendental, and so is `π` minus it).

Audit:

    cc -O2 -o tmd_atan2f tools/tmd/tmd_atan2f.c -lmpfr -lgmp -lpthread -lm
    ./tmd_atan2f v 80

prints the six and the summary `# values 0x32000000..0x40490fda, T = 2^-80: 6 hard ratio(s), …`.
-/
module

public import Mathri.F32.Ops
public import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Mathri.Real

/-- **The axiom of `atan2f_in`**: outside the tiny range, every binary32 lies more than
`2^-86·|atan2(y, x)|` from `atan2(y, x)`. -/
axiom atan2f_in_tmd : ∀ y x : Binary32, Fin32 y → Fin32 x → val y ≠ 0 → val x ≠ 0 →
  (0 < val x → 1 / 2 ^ 27 ≤ |val y| / |val x|) →
  ∀ z : Binary32, Fin32 z → |atan2R (val y) (val x)| / 2 ^ 86 < |val z - atan2R (val y) (val x)|

end Mathri.TMD
