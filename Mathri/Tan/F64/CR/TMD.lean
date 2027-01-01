/-
The one axiom of the correctly rounded binary64 `tan`: the table-maker's dilemma.

For a finite binary64 `x ≥ 2^-27` other than `tanHardX = 0x1.dffffffffff1fp-22`, every real within
`2^-122·|tan x|` of `tan x` rounds to nearest the same way as `tan x`; `tan(tanHardX)` rounds to
`tanHardY = 0x1.e000000000151p-22`. Negative inputs follow by oddness, and inputs below `2^-27`
need no axiom (`tan x` rounds to `x` there).

As the axioms of `sin` and `cos` (`Mathri.TMD.sin_tmd`, `Mathri.TMD.cos_tmd`), it is not decided
here. It rests on the published searches for hard-to-round cases of binary64 `tan`, whose results
CORE-MATH lists in `src/binary64/tan/tan.wc` (https://gitlab.inria.fr/core-math/core-math): every
input whose `tan` has at least 43 identical bits after the round bit, i.e. every input closer than
about `2^-96·|tan x|` to a rounding boundary, found by BaCSeL on `[0x1.d12ed0af1a27ep-27, 10.5·π)`
and by V. Lefèvre, T. Ly and P. Zimmermann ("Computing hard-to-round cases of sin, cos, tan in
double precision", ARITH 2026) on `[2^4, 2^1024)`. Below `0x1.d12ed0af1a27ep-27`, `tan x` lies below
the midpoint `x + ulp(x)/2`, the closer to it the larger `x`; the audit checks the largest such `x`.

Audit: `tools/tmd/tmd_tan.c` recomputes every listed input with MPFR. `tanHardX` is the one exception:
`tan x` is within `2^-132.4·|tan x|` of a midpoint (78 identical bits; CORE-MATH's `tan.c` returns it
from a table as well), and the tool checks its rounding. Of the others, the closest to a midpoint is
`0x1.67fffffffe845p-19`, at `2^-116.9·|tan x|`; four inputs come within `2^-114`. The bound
`2^-122` leaves five bits for inputs the searches might have missed.

    cc -O2 -o tmd_tan tools/tmd/tmd_tan.c -lmpfr -lgmp
    ./tmd_tan core-math/src/binary64/tan/tan.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Formats.Flocq

/-- The word of the one input too close to a midpoint, `0x1.dffffffffff1fp-22`. -/
def tanHardX : ℕ := 0x3e9dffffffffff1f

/-- The word of `RN(tan(tanHardX))`, `0x1.e000000000151p-22`. -/
def tanHardY : ℕ := 0x3e9e000000000151

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def tanB (x : ℝ) : ℝ := |Real.tan x| / 2 ^ 122

/-- The statement of the axiom. -/
def TanTMD : Prop :=
  (∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ val x → ExecFloat.Binary.toNatBits x ≠ tanHardX →
    Model.roundAt fmt (Real.tan (val x) - tanB (val x)) =
      Model.roundAt fmt (Real.tan (val x) + tanB (val x))) ∧
  Model.roundAt fmt (Real.tan (val (ExecFloat.Binary.ofNatBits tanHardX : Binary64))) =
    val (ExecFloat.Binary.ofNatBits tanHardY : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_tan.c`. -/
axiom tan_tmd : TanTMD

end Mathri.TMD
