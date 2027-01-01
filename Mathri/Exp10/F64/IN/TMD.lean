/-
The one axiom of `mathri_exp10_in`: the strict table-maker's dilemma of binary64 `exp10`.

For a finite binary64 `x` with `-1074 ≤ x·log2 10 < 1024`, `|x| ≥ 2^-56`, `x` none of the
integers `1 … 22` (where `10^x` is a binary64, `exp10Exact64`) and none of the three inputs of
`exp10InHard`, no finite binary64 lies within
`2^-118·10^x` of `10^x`, on the subnormal grid included: the bound of the axiom
`Mathri.TMD.exp10_tmd` of `mathri_exp10_cr`, with binary64 numbers in place of the midpoints
between them. `10^23`, a midpoint, is no exception here. Unlike `e^x`, `10^x = 1 + x·log 10 + …`
has no family of tiny inputs near the binary64 numbers next to `1`, so the bound holds down to
`2^-56`. Below, `10^x` lies strictly between `1` and a neighbor of it and no input needs the axiom;
`10^x` is no binary64 for any other input. Outside the range the result is beyond the finite
binary64 values or below the smallest positive one.

The three inputs of `exp10InHard`, `x0 = 0x1.d7d271ab4eeb4p-2` and `x0 ± 1`, come closer, at
`2^-118.45·10^x` below the binary64 above `10^x`: for them the axiom states the binary64 `c` below
`10^x` and the exponent `E` of `c`, with `c < 10^x < c + 2^(E-52)`, the next binary64.

As `exp10_tmd`, it is not decided here. It rests on the published searches for hard-to-round cases
of binary64 `exp10`, whose results CORE-MATH lists in `src/binary64/exp10/exp10.wc`
(https://gitlab.inria.fr/core-math/core-math), for all rounding modes, so near binary64 numbers as
well as midpoints.

Audit: `tools/tmd/tmd_exp10.c in` recomputes every listed input with MPFR, the integers but `1 … 22`,
the `2^20` inputs on each side of the crossings of `10^x` with `1 + 2^-52` and `1 - 2^-53`, and
around both ends of the range, and the enclosures of the three listed inputs. The closest of the
others is `-0x1.f28e0e25574a5p-32`, at `2^-113.48·10^x`. The bound leaves four bits for inputs
the searches might have missed.

    cc -O2 -o tmd_exp10 tools/tmd/tmd_exp10.c -lmpfr -lgmp -lpthread
    ./tmd_exp10 in core-math/src/binary64/exp10/exp10.wc   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The words of the binary64 integers `1 … 22`, where `10^x` is a binary64. -/
def exp10Exact64 : List Nat :=
  [0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000, 0x4010000000000000,
    0x4014000000000000, 0x4018000000000000, 0x401c000000000000, 0x4020000000000000,
    0x4022000000000000, 0x4024000000000000, 0x4026000000000000, 0x4028000000000000,
    0x402a000000000000, 0x402c000000000000, 0x402e000000000000, 0x4030000000000000,
    0x4031000000000000, 0x4032000000000000, 0x4033000000000000, 0x4034000000000000,
    0x4035000000000000, 0x4036000000000000]

/-- The inputs nearer than `2^-118·10^x` to a binary64: the word of `x`, that of the binary64 `c`
below `10^x`, and the exponent of `c`. -/
def exp10InHard : List (Nat × Nat × Int) :=
  [(0x3fdd7d271ab4eeb4, 0x40071ce472eb84c7, 1), (0x3ff75f49c6ad3bad, 0x403ce41d8fa665f9, 4),
    (0xbfe1416c72a588a6, 0x3fd27d838f22d09f, -2)]

/-- The statement of the axiom. -/
def Exp10InTMD : Prop :=
  (∀ x : Binary64, Fin64 x → -1074 ≤ val x * (Real.log 10 / Real.log 2) →
    val x * (Real.log 10 / Real.log 2) < 1024 → 1 / 2 ^ 56 ≤ |val x| →
    exp10Exact64.contains (ExecFloat.Binary.toNatBits x) = false →
    (exp10InHard.map (·.1)).contains (ExecFloat.Binary.toNatBits x) = false →
    ∀ y : Binary64, Fin64 y → (10 : ℝ) ^ val x / 2 ^ 118 < |val y - (10 : ℝ) ^ val x|) ∧
  ∀ p ∈ exp10InHard, val (d64 p.2.1) < (10 : ℝ) ^ val (d64 p.1) ∧
    (10 : ℝ) ^ val (d64 p.1) < val (d64 p.2.1) + 2 ^ (p.2.2 - 52)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp10.c in`. -/
axiom exp10_in_tmd : Exp10InTMD

end Mathri.TMD
