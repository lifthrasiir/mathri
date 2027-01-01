/-
The one axiom of the correctly rounded binary64 `cosh`: the table-maker's dilemma.

For a finite binary64 `x` with `|x| ≥ 2^-26` and `cosh x < 2^1024`, every real within
`2^-118·cosh x` of `cosh x` rounds to nearest the same way as `cosh x`. Inputs below `2^-26` in
magnitude need no axiom (`cosh x` rounds to `1` there, `Mathri.Sinh.roundAt_cosh_tiny`), and from
the overflow threshold up the result is `+∞`.

As the axioms of `exp` and `exp2`, it is not decided here. It rests on the published searches for
hard-to-round cases of binary64 `cosh`, whose results CORE-MATH lists in
`src/binary64/cosh/cosh.wc` (https://gitlab.inria.fr/core-math/core-math). `cosh` is even, so the
inputs `x ≥ 2^-26` cover all.

Audit: `tools/tmd/tmd_hyp64.c` recomputes every listed input with MPFR, and the `2^20` words around
`2^-26`, `2^-27`, `1/8`, `19`, `26` and below the overflow threshold, both signs. The closest is
`0x1.ea5f2f2e4b0c5p+1`, at `2^-110.65·cosh x`. The bound `2^-118` leaves seven bits for inputs the
searches might have missed; the accurate path (`Mathri.Sinh.chAcc_spec`) computes `cosh x` within
`2^-123·cosh x` and needs it.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def coshB (x : ℝ) : ℝ := Real.cosh x / 2 ^ 118

/-- The statement of the axiom. -/
def CoshTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → Real.cosh (val x) < 2 ^ 1024 →
    Model.roundAt fmt (Real.cosh (val x) - coshB (val x)) =
      Model.roundAt fmt (Real.cosh (val x) + coshB (val x))

/-- **The axiom**, to be checked against the published hard-to-round cases. -/
axiom cosh_tmd : CoshTMD

end Mathri.TMD
