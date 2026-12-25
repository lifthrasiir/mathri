/-
`csc`, the cosecant `1 / sin x`. Its promises are those of `cot` (`Mathri.Special.Cot.PoleSpec32CR`, …) for
`cscR`: `csc(±0) = ±∞`, NaN and `±∞` give NaN, and the overflow of `0 < |x| ≤ 2^-128` rounds as
IEEE 754's.
-/
module

public import Mathri.Special.Cot.Spec

@[expose] public section

namespace Mathri.Special.Csc

/-- The cosecant, `1 / sin x`. -/
noncomputable def cscR (x : ℝ) : ℝ := 1 / Real.sin x

end Mathri.Special.Csc
