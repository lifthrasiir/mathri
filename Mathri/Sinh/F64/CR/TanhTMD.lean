/-
The one axiom of the correctly rounded binary64 `tanh`: the table-maker's dilemma.

For a finite binary64 `x` with `2^-26 ≤ x` below the word `0x40330fc1931f09ca` (from which
`RN(tanh x) = 1`, `Mathri.Sinh.thCR_one`), either `x` is listed together with the word of
`RN(tanh x)`, or every real within `2^-118·tanh x` of `tanh x` rounds to nearest the same way as
`tanh x`. `tanh` is odd, so the positive inputs cover all; below `2^-26` no axiom is needed
(`Mathri.Sinh.thCR_tiny`, `thCR_b27`).

As the axioms of `exp` and `cosh`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `tanh`, whose results CORE-MATH lists in
`src/binary64/tanh/tanh.wc` (https://gitlab.inria.fr/core-math/core-math).

Audit: `tools/tmd/tmd_hyp64.c` recomputes every listed input with MPFR, and the `2^20` words around
`2^-26`, `2^-27`, `1/8`, `19` and `0x40330fc1931f09ca`, both signs. One input is closer than
`2^-118`: `0x1.e0000000000e1p-22`, at `2^-132.43·tanh x`, listed here with the word of
`RN(tanh x) = 0x1.dfffffffffeafp-22`; every other is farther. The accurate path
(`Mathri.Sinh.thCRAcc_spec`) computes `tanh x` within `2^-118·tanh x` and needs the bound.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The inputs `x > 0` whose `tanh x` lies too close to a rounding boundary, with the word of
`RN(tanh x)`. -/
def tanhHard : List (ℕ × ℕ) := [(0x3e9e0000000000e1, 0x3e9dfffffffffeaf)]

/-- The statement of the axiom. -/
def TanhTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ val x →
    ExecFloat.Binary.toNatBits x < 0x40330fc1931f09ca →
    match tanhHard.lookup (ExecFloat.Binary.toNatBits x) with
    | some y => Model.roundAt fmt (Real.tanh (val x)) = val (ExecFloat.Binary.ofNatBits y : Binary64)
    | none => Model.roundAt fmt (Real.tanh (val x) - Real.tanh (val x) / 2 ^ 118) =
        Model.roundAt fmt (Real.tanh (val x) + Real.tanh (val x) / 2 ^ 118)

/-- **The axiom**, to be checked against the published hard-to-round cases. -/
axiom tanh_tmd : TanhTMD

end Mathri.TMD
