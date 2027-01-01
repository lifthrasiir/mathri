/-
The one axiom of `mathri_exp10m1_in`: the strict table-maker's dilemma of binary64 `exp10m1`.

For a finite binary64 `x ≠ 0` with `-0x1.041704c068efp+4 < x`, `10^x - 1 < 2^1024`, `x` none of
the integers `1 … 15` (where `10^x - 1` is a binary64, `exp10m1Exact64`) and none of the inputs of
`exp10m1InHard`, no finite binary64 lies within `2^-118·|10^x - 1|` of `10^x - 1`, on the subnormal
grid included: the bound of `Mathri.TMD.exp10m1_tmd` of `mathri_exp10m1_cr`, with binary64 numbers
in place of the midpoints. `10^16 - 1`, a midpoint, is no exception here. `10^x - 1` is no binary64
for any other `x ≠ 0` (`10^x` is irrational for a non-integer rational `x`, and `10^n - 1` is odd
with more than 53 bits from `n = 16` up). Unlike `e^x - 1`, `10^x - 1 = x·log 10 + …` has no family
of tiny inputs near the binary64 numbers. From the lower end down `10^x - 1` lies strictly between
`-1` and `-1 + 2^-53`, and from `1024·log10 2` up above the largest finite binary64: there the
program needs no axiom.

The two inputs of `exp10m1InHard` come closer: `0x1.75f49c6ad3badp+0` (at `2^-118.39·|10^x - 1|`)
and `-0x1.1416c72a588a6p-1` (`2^-119.74`), two of the inputs of `exp10`'s `exp10InHard` (where `10^x`
lies near a binary64 that `-1` keeps one). For each the axiom states the two adjacent binary64
numbers (their words) that `10^x - 1` lies strictly between.

As `exp10m1_tmd`, it is not decided here. It rests on the published searches for hard-to-round
cases of binary64 `exp10m1` over both signs and every binade down to the subnormals, whose results
CORE-MATH lists in `src/binary64/exp10m1/exp10m1.wc` (https://gitlab.inria.fr/core-math/core-math),
for every rounding mode, so near binary64 numbers as well as midpoints.

Audit: `tools/tmd/tmd_exp10m1.c in` recomputes every listed input with both signs with MPFR, the
integers `-308 … 308` but `1 … 15`, the `2^20` inputs on each side of `0` (the subnormal inputs),
of the lower end, of `-53·log10 2` (where `10^x - 1` crosses `-1 + 2^-53`) and of the upper end,
the `2^16` inputs on each side of each integer `1 … 16`, and the brackets of the two listed inputs.
Of the 10,936,750 other inputs the closest is `0x1.d7d271ab4eeb4p-2`, at `2^-117.83·|10^x - 1|` from
a binary64.

    cc -O2 -o tmd_exp10m1 tools/tmd/tmd_exp10m1.c -lmpfr -lgmp -lpthread
    ./tmd_exp10m1 in core-math/src/binary64/exp10m1/exp10m1.wc   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The words of the binary64 integers `1 … 15`, where `10^x - 1` is a binary64. -/
def exp10m1Exact64 : List ℕ :=
  [0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000, 0x4010000000000000,
    0x4014000000000000, 0x4018000000000000, 0x401c000000000000, 0x4020000000000000,
    0x4022000000000000, 0x4024000000000000, 0x4026000000000000, 0x4028000000000000,
    0x402a000000000000, 0x402c000000000000, 0x402e000000000000]

/-- The inputs nearer than `2^-118·|10^x - 1|` to a binary64: the words of `x`, of the binary64
below `10^x - 1` and of the one above. -/
def exp10m1InHard : List (ℕ × ℕ × ℕ) :=
  [(0x3ff75f49c6ad3bad, 0x403be41d8fa665f9, 0x403be41d8fa665fa),
    (0xbfe1416c72a588a6, 0xbfe6c13e386e97b1, 0xbfe6c13e386e97b0)]

/-- The statement of the axiom. -/
def Exp10m1InTMD : Prop :=
  (∀ x : Binary64, Fin64 x → val x ≠ 0 → -(285971887188207 / 2 ^ 44) < val x →
    (10 : ℝ) ^ val x - 1 < 2 ^ 1024 →
    exp10m1Exact64.contains (ExecFloat.Binary.toNatBits x) = false →
    (∀ h ∈ exp10m1InHard, ExecFloat.Binary.toNatBits x ≠ h.1) →
    ∀ y : Binary64, Fin64 y →
      |(10 : ℝ) ^ val x - 1| / 2 ^ 118 < |val y - ((10 : ℝ) ^ val x - 1)|) ∧
  ∀ h ∈ exp10m1InHard,
    val (ExecFloat.Binary.ofNatBits h.2.1 : Binary64) <
        (10 : ℝ) ^ val (ExecFloat.Binary.ofNatBits h.1 : Binary64) - 1 ∧
      (10 : ℝ) ^ val (ExecFloat.Binary.ofNatBits h.1 : Binary64) - 1 <
        val (ExecFloat.Binary.ofNatBits h.2.2 : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_exp10m1.c in`. -/
axiom exp10m1_in_tmd : Exp10m1InTMD

end Mathri.TMD
