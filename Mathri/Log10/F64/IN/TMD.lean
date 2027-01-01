/-
The one axiom of `mathri_log10_in`: the strict table-maker's dilemma of binary64 `log10`.

For a finite binary64 `x > 0` other than the powers of ten `10^k` (`k = 0 … 22`, `Mathri.Log10.log10Pow`, where
`log10 x = k`) and `log10InHardX = 0x1.ce41d8fa665fap+4`, no finite binary64 lies within
`2^-119·|log10 x|` of `log10 x`. This is the axiom `Mathri.TMD.log10_tmd` of `mathri_log10_cr` with
binary64 numbers in place of the midpoints between them, and the same bound `log10B`.
`log10(log10InHardX)` lies within `2^-120.2·|log10 x|` of a binary64; the axiom states the two
binary64 numbers `log10InHardLo = 0x1.75f49c6ad3badp+0` and `log10InHardHi = 0x1.75f49c6ad3baep+0`
strictly around it.

As `log10_tmd`, it is not decided here. It rests on the published searches for hard-to-round cases of
binary64 `log10`, whose results CORE-MATH lists in `src/binary64/log10/log10.wc`
(https://gitlab.inria.fr/core-math/core-math); these searches look for inputs near binary64 numbers
as well as midpoints.

Audit: `tools/tmd/tmd_log10.c in` (from `tools/tmd/tmd_log.c`) recomputes every
listed input with MPFR, and the `2^21` inputs around `1` and around `2^-1022`. Of the inputs but the
exception, the closest is `0x1.27d838f22d0ap-2`, at `2^-118.76·|log10 x|`. The bound `2^-119` is what
the accurate path of `mathri_log10_cr` reaches (`2^-120 + 2^-180`, `Mathri.Log10.lgT_err`).

    cc -O2 -o tmd_log10 tools/tmd/tmd_log10.c -lmpfr -lgmp
    ./tmd_log10 in core-math/src/binary64/log10/log10.wc      # prints OK and exits with 0
-/
module

public import Mathri.Log10.F64.CR.TMD
public import Mathri.Log10.F64.Pow

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The word of the one input too close to a binary64, `0x1.ce41d8fa665fap+4`. -/
def log10InHardX : ℕ := 0x403ce41d8fa665fa

/-- The word of the binary64 just below its `log10`, `0x1.75f49c6ad3badp+0`. -/
def log10InHardLo : ℕ := 0x3ff75f49c6ad3bad

/-- The word of the binary64 just above its `log10`, `0x1.75f49c6ad3baep+0`. -/
def log10InHardHi : ℕ := 0x3ff75f49c6ad3bae

/-- The statement of the axiom. -/
def Log10InTMD : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x → ExecFloat.Binary.toNatBits x ∉ Mathri.Log10.log10Pow →
    ExecFloat.Binary.toNatBits x ≠ log10InHardX →
    ∀ y : Binary64, Fin64 y → log10B (val x) < |val y - Real.logb 10 (val x)|) ∧
  val (ExecFloat.Binary.ofNatBits log10InHardLo : Binary64) <
      Real.logb 10 (val (ExecFloat.Binary.ofNatBits log10InHardX : Binary64)) ∧
    Real.logb 10 (val (ExecFloat.Binary.ofNatBits log10InHardX : Binary64)) <
      val (ExecFloat.Binary.ofNatBits log10InHardHi : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tmd_log10.c in`. -/
axiom log10_in_tmd : Log10InTMD

end Mathri.TMD
