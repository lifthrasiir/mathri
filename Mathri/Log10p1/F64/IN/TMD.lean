/-
The one axiom of `mathri_log10p1_in`: the strict table-maker's dilemma of binary64 `log10p1`.

For a finite nonzero binary64 `x > -1` other than the exact cases `10^k - 1` (`k = 1 … 15`,
`log10p1Exact`, where `log10(1 + x) = k`) and `log10p1InHardX = 0x1.be41d8fa665fap+4`, no finite
binary64 lies within `2^-119·|log10(1 + x)|` of `log10(1 + x)`. This is the axiom
`Mathri.TMD.log10p1_tmd` of `mathri_log10p1_cr` with binary64 numbers in place of the midpoints
between them, and a bound one bit tighter. `1 + log10p1InHardX = 0x1.ce41d8fa665fap+4` is the hard
case of `log10_in` (`Mathri.TMD.log10InHardX`): `log10(1 + x)` lies within `2^-120.2·|log10(1 + x)|`
of a binary64, and the axiom states the two binary64 numbers `log10p1InHardLo =
0x1.75f49c6ad3badp+0` and `log10p1InHardHi = 0x1.75f49c6ad3baep+0` strictly around it. Subnormal
results are included: the bound is relative to `|log10(1 + x)|`, the binary64 numbers those of the
subnormal grid.

As `log10p1_tmd`, it is not decided here. It rests on the published searches for hard-to-round cases
of binary64 `log10p1`, whose results CORE-MATH lists in `src/binary64/log10p1/log10p1.wc`
(https://gitlab.inria.fr/core-math/core-math); these searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes.

Audit: `tools/tmd/tmd_log10p1.c in` recomputes with MPFR (400 bits) every listed input, both signs, and
its two neighbours, and the inputs around the branch points (as for `log10p1_tmd`). The closest
inputs but the exception are `0x1.e39c8e5d7099p+0` at `2^-118.53·|log10(1 + x)|` and
`-0x1.6c13e386e97bp-1` at `2^-118.76`, inside the `2^-118` of `log10p1_tmd` and outside the
`2^-119` here, which is what the accurate paths need (`2^-120 + 2^-180` for `|x| ≥ 2^-26`, `2^-120`
for `|x| < 2^-53`). Below `2^-125`, where `log10(1 + x)` is `x/ln 10` within `2^-125` relative, the
tool also checks the statement for every input, by the continued fractions of `1/ln 10`, `2/ln 10`
and `4/ln 10`.

    cc -O2 -o tmd_log10p1 tools/tmd/tmd_log10p1.c -lmpfr -lgmp
    ./tmd_log10p1 in core-math/src/binary64/log10p1/log10p1.wc     # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops
public import Mathri.Log10p1.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 Mathri.Log10p1 FloatLib.Floats

/-- The words of the exact cases `10^k - 1`, `k = 1 … 15`. -/
def log10p1Exact : List ℕ :=
  [0x4022000000000000, 0x4058c00000000000, 0x408f380000000000, 0x40c3878000000000,
   0x40f869f000000000, 0x412e847e00000000, 0x416312cfe0000000, 0x4197d783fc000000,
   0x41cdcd64ff800000, 0x4202a05f1ff80000, 0x42374876e7ff0000, 0x426d1a94a1ffe000,
   0x42a2309ce53ffe00, 0x42d6bcc41e8fffc0, 0x430c6bf52633fff8]

/-- The word of the one input too close to a binary64, `0x1.be41d8fa665fap+4`. -/
def log10p1InHardX : ℕ := 0x403be41d8fa665fa

/-- The word of the binary64 just below its `log10p1`, `0x1.75f49c6ad3badp+0`. -/
def log10p1InHardLo : ℕ := 0x3ff75f49c6ad3bad

/-- The word of the binary64 just above its `log10p1`, `0x1.75f49c6ad3baep+0`. -/
def log10p1InHardHi : ℕ := 0x3ff75f49c6ad3bae

/-- The statement of the axiom. -/
def Log10p1InTMD : Prop :=
  (∀ x : Binary64, Fin64 x → -1 < val x → val x ≠ 0 →
    ExecFloat.Binary.toNatBits x ∉ log10p1Exact → ExecFloat.Binary.toNatBits x ≠ log10p1InHardX →
    ∀ y : Binary64, Fin64 y → |l10p1 (val x)| / 2 ^ 119 < |val y - l10p1 (val x)|) ∧
  val (ExecFloat.Binary.ofNatBits log10p1InHardLo : Binary64) <
      l10p1 (val (ExecFloat.Binary.ofNatBits log10p1InHardX : Binary64)) ∧
    l10p1 (val (ExecFloat.Binary.ofNatBits log10p1InHardX : Binary64)) <
      val (ExecFloat.Binary.ofNatBits log10p1InHardHi : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_log10p1.c in`. -/
axiom log10p1_in_tmd : Log10p1InTMD

end Mathri.TMD
