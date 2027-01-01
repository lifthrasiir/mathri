/-
The one axiom of `mathri_sin_in`: the strict table-maker's dilemma of binary64 `sin`.

For a finite binary64 `x ≥ 2^-26` other than the 6 exceptions of `sinInHard`, no finite binary64
lies within `2^-124·|sin x|` of `sin x`; for each exception, `sin x` lies strictly between the two
stated binary64 numbers, which are consecutive. Negative inputs follow by oddness, and inputs below
`2^-26` need no axiom (`sin x` lies strictly between `x` and the binary64 next to it toward zero
there).

As the axiom `Mathri.TMD.sin_tmd` of `mathri_sin_cr`, it is not decided here. It rests on the same
published searches for hard-to-round cases of binary64 `sin`, whose results CORE-MATH lists in
`src/binary64/sin/sin.wc` (https://gitlab.inria.fr/core-math/core-math). These searches look for
inputs near binary64 numbers as well as midpoints, for all rounding modes (BaCSeL's
`-rnd_mode all`), and the list holds about as many of each kind. It starts at
`0x1.7137449123d0bp-26`; below it `sin x` moves monotonically toward a binary64 and stays far from
it (`tools/tmd/tmd_sin.c` checks both ends).

The exceptions, with their distances relative to `|sin x|`:

    0x1.e0000000001c2p-20   2^-126.01
    0x1.e000000000708p-19   2^-120.01
    0x1.fe767739d0f6dp-2    2^-119.00
    0x1.6c6cbc45dc8dep+5    2^-121.97
    0x1.b951f1572eba5p+23   2^-119.06
    0x1.6ac5b262ca1ffp+849  2^-122.78

Audit: `tools/tmd/tmd_sin.c in` recomputes every listed input with MPFR and checks the exceptions' ends.
Of the others, the closest is `0x1.504cac51f1eafp+131`, at `2^-118.86·|sin x|`. The bound `2^-124`
leaves five bits for inputs the searches might have missed.

    cc -O2 -o tmd_sin tools/tmd/tmd_sin.c -lmpfr -lgmp
    ./tmd_sin in core-math/src/binary64/sin/sin.wc   # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The exceptions: the words of `x > 0` and of the binary64 numbers just below and
above `sin x`. -/
def sinInHard : List (ℕ × ℕ × ℕ) := [
  (0x3ebe0000000001c2, 0x3ebdfffffffff02e, 0x3ebdfffffffff02f),
  (0x3ece000000000708, 0x3ecdffffffffc0b8, 0x3ecdffffffffc0b9),
  (0x3fdfe767739d0f6d, 0x3fde9950730c4695, 0x3fde9950730c4696),
  (0x4046c6cbc45dc8de, 0x3fefffffffffffff, 0x3ff0000000000000),
  (0x416b951f1572eba5, 0xbff0000000000000, 0xbfefffffffffffff),
  (0x7506ac5b262ca1ff, 0x3fefffffffffffff, 0x3ff0000000000000)]

/-- The half-width of the interval that the axiom says holds no binary64. -/
noncomputable def sinInB (x : ℝ) : ℝ := |Real.sin x| / 2 ^ 124

/-- The statement of the axiom. -/
def SinInTMD : Prop :=
  (∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ val x →
    (∀ h ∈ sinInHard, ExecFloat.Binary.toNatBits x ≠ h.1) →
    ∀ y : Binary64, Fin64 y → sinInB (val x) < |val y - Real.sin (val x)|) ∧
  ∀ h ∈ sinInHard,
    val (ExecFloat.Binary.ofNatBits h.2.1 : Binary64) <
        Real.sin (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) ∧
      Real.sin (val (ExecFloat.Binary.ofNatBits h.1 : Binary64)) <
        val (ExecFloat.Binary.ofNatBits h.2.2 : Binary64)

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_sin.c in`. -/
axiom sin_in_tmd : SinInTMD

end Mathri.TMD
