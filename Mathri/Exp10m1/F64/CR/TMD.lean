/-
The one axiom of the correctly rounded binary64 `exp10m1`: the table-maker's dilemma.

For a finite binary64 `x ≠ 0` with `-0x1.041704c068efp+4 < x` and `10^x - 1 < 2^1024`, every real
within `2^-118·|10^x - 1|` of `10^x - 1` rounds to nearest the same way as `10^x - 1`, on the
subnormal grid included. From the lower end down `10^x - 1` rounds to `-1` (`10^x < 2^-54` there),
and from `1024·log10 2` up the result is `+∞`. At the integers `1 … 15`, `10^x - 1` is a binary64,
half an ulp from the midpoints. At `x = 16` it is a midpoint itself (`10^16 - 1` is odd and has 54
bits), so the statement leaves it out.

As the axioms of `exp10` and `expm1`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `exp10m1` over both signs and every binade down to the subnormals,
whose results CORE-MATH lists in `src/binary64/exp10m1/exp10m1.wc`
(https://gitlab.inria.fr/core-math/core-math).

Audit: `tools/tmd/tmd_exp10m1.c` recomputes every listed input with both signs with MPFR, the integers
`-308 … 308`, and the `2^20` inputs on each side of `0` (the subnormal inputs), of the lower end, of
`16` and of the upper end. The closest is `0x1.d7bb801f07667p-46`, at `2^-114.97·|10^x - 1|`. The
bound `2^-118` leaves three bits for inputs the searches might have missed.

    cc -O2 -o tmd_exp10m1 tools/tmd/tmd_exp10m1.c -lmpfr -lgmp -lpthread
    ./tmd_exp10m1 core-math/src/binary64/exp10m1/exp10m1.wc   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def exp10m1B (x : ℝ) : ℝ := |(10 : ℝ) ^ x - 1| / 2 ^ 118

/-- The statement of the axiom. -/
def Exp10m1TMD : Prop :=
  ∀ x : Binary64, Fin64 x → val x ≠ 0 → -(285971887188207 / 2 ^ 44) < val x →
    (10 : ℝ) ^ val x - 1 < 2 ^ 1024 → ExecFloat.Binary.toNatBits x ≠ 0x4030000000000000 →
    Model.roundAt fmt ((10 : ℝ) ^ val x - 1 - exp10m1B (val x)) =
      Model.roundAt fmt ((10 : ℝ) ^ val x - 1 + exp10m1B (val x))

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp10m1.c`. -/
axiom exp10m1_tmd : Exp10m1TMD

end Mathri.TMD
