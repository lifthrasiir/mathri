/-
The one axiom of the correctly rounded binary64 `exp10`: the table-maker's dilemma.

For a finite binary64 `x` with `-1075 < x·log2 10 < 1024` and `|x| ≥ 2^-56`, every real within
`2^-118·10^x` of `10^x` rounds to nearest the same way as `10^x`, on the subnormal grid included.
Inputs below `2^-56` in magnitude need no axiom (`10^x` rounds to `1` there), and outside the range
the result is `+∞` or `+0`. At the integers `1 … 22`, `10^x` is a binary64, half an ulp from the
midpoints. At `x = 23` it is a midpoint itself (`5^23` has 54 bits), so the statement leaves it out:
the program returns `RN(10^23)` there as the product `RN(10^11·10^12)` of two binary64 numbers.

As the axioms of `exp2` and `exp`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `exp10` (Lefèvre's, and BaCSeL's over every binade of the result,
the subnormal ones included), whose results CORE-MATH lists in `src/binary64/exp10/exp10.wc`
(https://gitlab.inria.fr/core-math/core-math), inputs of both signs.

Audit: `tools/tmd/tmd_exp10.c` recomputes every listed input but `23` with MPFR, the integers `1 … 22`, the `2^21` inputs around each
of the two crossings of tiny inputs with the midpoints `1 - 2^-54` and `1 + 2^-53`, and those
around both ends of the range. The closest is `0x1.a83b1cf77989p-26`, at `2^-113.57·10^x`. The
bound `2^-118` leaves four bits for inputs the searches might have missed.

    cc -O2 -o tmd_exp10 tools/tmd/tmd_exp10.c -lmpfr -lgmp -lpthread
    ./tmd_exp10 core-math/src/binary64/exp10/exp10.wc      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def exp10B (x : ℝ) : ℝ := (10 : ℝ) ^ x / 2 ^ 118

/-- The statement of the axiom. -/
def Exp10TMD : Prop :=
  ∀ x : Binary64, Fin64 x → -1075 < val x * (Real.log 10 / Real.log 2) →
    val x * (Real.log 10 / Real.log 2) < 1024 → 1 / 2 ^ 56 ≤ |val x| →
    ExecFloat.Binary.toNatBits x ≠ 0x4037000000000000 →
    Model.roundAt fmt ((10 : ℝ) ^ val x - exp10B (val x)) =
      Model.roundAt fmt ((10 : ℝ) ^ val x + exp10B (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp10.c`. -/
axiom exp10_tmd : Exp10TMD

end Mathri.TMD
