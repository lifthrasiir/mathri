/-
The one axiom of `mathri_cos_in`: the strict table-maker's dilemma of binary64 `cos`.

For a finite binary64 `x ≥ 2^-27` other than the 9 exceptions of `cosInHard`, no finite binary64
lies within `2^-124·|cos x|` of `cos x`; for each exception, `cos x` lies strictly between the two
stated binary64 numbers, which are consecutive. Negative inputs follow by evenness, and inputs below
`2^-27` need no axiom (`cos x` lies strictly between `1 - 2^-53` and `1` there, or is `1` at zero).

As the axiom `Mathri.TMD.cos_tmd` of `mathri_cos_cr`, it is not decided here. It rests on the same
published searches for hard-to-round cases of binary64 `cos`, whose results CORE-MATH lists in
`src/binary64/cos/cos.wc` (https://gitlab.inria.fr/core-math/core-math). These searches look for
inputs near binary64 numbers as well as midpoints, for all rounding modes (BaCSeL's
`-rnd_mode all`), and the list holds about as many of each kind. It starts at
`0x1.6a09e667f3a63p-27`; below it `cos x` moves monotonically toward a binary64 and stays far from
it (`tools/tmd/tmd_cos.c` checks both ends).

The exceptions, with their distances relative to `|cos x|`:

    0x1.8000000000009p-23   2^-142.23
    0x1.8000000000024p-22   2^-136.23
    0x1.800000000009p-21    2^-130.23
    0x1.20000000000f3p-20   2^-126.72
    0x1.800000000024p-20    2^-124.23
    0x1.e000000000465p-20   2^-122.30
    0x1.20000000003ccp-19   2^-120.72
    0x1.6c6cbc45dc8dep+6    2^-119.97
    0x1.6ac5b262ca1ffp+850  2^-120.78

Audit: `tools/tmd/tmd_cos.c in` recomputes every listed input with MPFR and checks the exceptions' ends.
Of the others, the closest is `0x1.6ac5b262ca1ffp+851`, at `2^-118.78·|cos x|`. The bound `2^-124`
leaves five bits for inputs the searches might have missed.

    cc -O2 -o tmd_cos tools/tmd/tmd_cos.c -lmpfr -lgmp
    ./tmd_cos in core-math/src/binary64/cos/cos.wc   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The exceptions: the words of `x > 0` and of the binary64 numbers just below and
above `cos x`. -/
def cosInHard : List (ℕ × ℕ × ℕ) := [
  (0x3e88000000000009, 0x3fefffffffffff70, 0x3fefffffffffff71),
  (0x3e98000000000024, 0x3feffffffffffdc0, 0x3feffffffffffdc1),
  (0x3ea8000000000090, 0x3feffffffffff700, 0x3feffffffffff701),
  (0x3eb20000000000f3, 0x3fefffffffffebc0, 0x3fefffffffffebc1),
  (0x3eb8000000000240, 0x3fefffffffffdc00, 0x3fefffffffffdc01),
  (0x3ebe000000000465, 0x3fefffffffffc7c0, 0x3fefffffffffc7c1),
  (0x3ec20000000003cc, 0x3fefffffffffaf00, 0x3fefffffffffaf01),
  (0x4056c6cbc45dc8de, 0xbff0000000000000, 0xbfefffffffffffff),
  (0x7516ac5b262ca1ff, 0xbff0000000000000, 0xbfefffffffffffff)]

/-- The half-width of the interval that the axiom says holds no binary64. -/
noncomputable def cosInB (x : ℝ) : ℝ := |Real.cos x| / 2 ^ 124

/-- The statement of the axiom. -/
def CosInTMD : Prop :=
  (∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ val x →
    (∀ h ∈ cosInHard, ExecFloat.Binary.toNatBits x ≠ h.1) →
    ∀ y : Binary64, Fin64 y → cosInB (val x) < |val y - Real.cos (val x)|) ∧
  ∀ h ∈ cosInHard,
    val (ExecFloat.Binary.ofNatBits h.2.1 : Binary64) <
        Real.cos (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) ∧
      Real.cos (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) <
        val (ExecFloat.Binary.ofNatBits h.2.2 : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_cos.c in`. -/
axiom cos_in_tmd : CosInTMD

end Mathri.TMD
