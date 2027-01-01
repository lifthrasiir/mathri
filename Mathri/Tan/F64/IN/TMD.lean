/-
The one axiom of `mathri_tan_in`: the strict table-maker's dilemma of binary64 `tan`.

For a finite binary64 `x ≥ 2^-27` other than the 2 exceptions of `tanInHard`, no finite binary64
lies within `2^-122·|tan x|` of `tan x`; for each exception, `tan x` lies strictly between the two
stated binary64 numbers, which are consecutive. Negative inputs follow by oddness, and inputs below
`2^-27` need no axiom (`tan x` lies strictly between `x` and the binary64 next to it away from zero
there).

As the axiom `Mathri.TMD.tan_tmd` of `mathri_tan_cr`, it is not decided here. It rests on the same
published searches for hard-to-round cases of binary64 `tan`, whose results CORE-MATH lists in
`src/binary64/tan/tan.wc` (https://gitlab.inria.fr/core-math/core-math). These searches look for
inputs near binary64 numbers as well as midpoints, for all rounding modes (BaCSeL's
`-rnd_mode all`), and the list holds about as many of each kind. It starts at
`0x1.d12ed0af1a27ep-27`; below it `tan x` moves monotonically toward a binary64 and stays far from
it (`tools/tmd/tmd_tan.c` checks both ends).

The exceptions, with their distances relative to `|tan x|`:

    0x1.dfffffffffc7cp-21   2^-126.43
    0x1.dfffffffff1fp-20    2^-120.43

Audit: `tools/tmd/tmd_tan.c in` recomputes every listed input with MPFR and checks the exceptions' ends.
Of the others, the closest is `0x1.20e3e80d2b617p+990`, at `2^-115.05·|tan x|`. The bound `2^-122`
leaves five bits for inputs the searches might have missed.

    cc -O2 -o tmd_tan tools/tmd/tmd_tan.c -lmpfr -lgmp
    ./tmd_tan in core-math/src/binary64/tan/tan.wc   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The exceptions: the words of `x > 0` and of the binary64 numbers just below and
above `tan x`. -/
def tanInHard : List (ℕ × ℕ × ℕ) := [
  (0x3eadfffffffffc7c, 0x3eae000000000545, 0x3eae000000000546),
  (0x3ebdfffffffff1f0, 0x3ebe000000001517, 0x3ebe000000001518)]

/-- The half-width of the interval that the axiom says holds no binary64. -/
noncomputable def tanInB (x : ℝ) : ℝ := |Real.tan x| / 2 ^ 122

/-- The statement of the axiom. -/
def TanInTMD : Prop :=
  (∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ val x →
    (∀ h ∈ tanInHard, ExecFloat.Binary.toNatBits x ≠ h.1) →
    ∀ y : Binary64, Fin64 y → tanInB (val x) < |val y - Real.tan (val x)|) ∧
  ∀ h ∈ tanInHard,
    val (ExecFloat.Binary.ofNatBits h.2.1 : Binary64) <
        Real.tan (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) ∧
      Real.tan (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) <
        val (ExecFloat.Binary.ofNatBits h.2.2 : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_tan.c in`. -/
axiom tan_in_tmd : TanInTMD

end Mathri.TMD
