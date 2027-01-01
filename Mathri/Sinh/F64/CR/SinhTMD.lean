/-
The one axiom of the correctly rounded binary64 `sinh`: the table-maker's dilemma.

For a finite binary64 `x` with `|x| ≥ 2^-26` and `|sinh x| < 2^1024`, every real within
`2^-118·|sinh x|` of `sinh x` rounds to nearest the same way as `sinh x`. Inputs below `2^-26` in
magnitude need no axiom (`sinh x` rounds to `x` there, `Mathri.Sinh.roundAt_sinh_tiny`), and from
the overflow threshold up the result is `±∞`.

As the axioms of `exp`, `exp2` and `cosh`, it is not decided here. It rests on the published searches
for hard-to-round cases of binary64 `sinh`, whose results CORE-MATH lists in
`src/binary64/sinh/sinh.wc` (https://gitlab.inria.fr/core-math/core-math). `sinh` is odd and
rounding to nearest is symmetric, so the inputs `x ≥ 2^-26` cover all.

Audit: `tools/tmd/tmd_hyp64.c` recomputes every listed input with MPFR, and the `2^20` words around
`2^-26`, `2^-27`, `1/8`, `19`, `26` and below the overflow threshold, both signs. The closest is
`0x1.897374d74de2ap-13`, at `2^-110.09·|sinh x|`. The bound `2^-118` leaves seven bits for inputs the
searches might have missed; the accurate paths (`Mathri.Sinh.shAccSPath_spec`, `shAccBPath_spec`)
compute `sinh |x|` within `2^-118·sinh |x|` and need it.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def sinhB (x : ℝ) : ℝ := |Real.sinh x| / 2 ^ 118

/-- The statement of the axiom. -/
def SinhTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → |Real.sinh (val x)| < 2 ^ 1024 →
    Model.roundAt fmt (Real.sinh (val x) - sinhB (val x)) =
      Model.roundAt fmt (Real.sinh (val x) + sinhB (val x))

/-- **The axiom**, to be checked against the published hard-to-round cases. -/
axiom sinh_tmd : SinhTMD

end Mathri.TMD
