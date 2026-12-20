/-
The binary64 `tgamma`'s middle path (`Mathri.Tgamma.tgMid`) on `2^-56 ≤ |x| < 8.5`, `x` not a
non-positive integer: within one ulp of `Γ(x)`, for FMA and without (`tgMid_spec`).
-/
module

public import Mathri.Tgamma.F64.MidFn
public import Mathri.F64.EFT
import Mathri.Tgamma.F64.MidRed
import Mathri.Tgamma.F64.MidPos
import Mathri.Tgamma.F64.MidNeg

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats

/-- **The middle path.** -/
theorem tgMid_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx0 : 1 / 2 ^ 56 ≤ |val x|)
    (hx : |val x| < 17 / 2) (hpole : ∀ j : ℤ, j ≤ 0 → val x ≠ j) :
    Fin64 (tgMid nf x) ∧ |val (tgMid nf x) - Real.Gamma (val x)| ≤ ulp (Real.Gamma (val x)) := by
  obtain ⟨n, hn, fr, vr, ft, vt, g1, g2, g3, g4, g5, g6⟩ := tgRed_spec fx hx0 (hx.le.trans (by norm_num))
  rcases le_or_gt n 0 with h | h
  · exact tgMid_neg nf fx hx0 hx hpole hn fr vr h ft vt g1 g2 g3 g4 g5 g6
  · exact tgMid_pos nf fx hx hn fr vr h g1 g2 g3 g4 g5 g6

end Mathri.Tgamma
