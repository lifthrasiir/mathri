/-
`log 2π` to `2^-60` (`log_two_pi_mem`), from Mathlib's bounds on `π` and FloatLib's interval logarithm.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
import FloatLib.Numerics.Enclosure.Elementary.Image

@[expose] public section

namespace Mathri.Real

/-- `log 2π` to `2^-60`. -/
theorem log_two_pi_mem : (18378770664093454835 / 10 ^ 19 : ℝ) - 1 / 2 ^ 60 ≤ Real.log (2 * Real.pi) ∧
    Real.log (2 * Real.pi) ≤ (18378770664093454836 / 10 ^ 19 : ℝ) + 1 / 2 ^ 60 := by
  have hc : (FloatLib.Numerics.Enclosure.logInterval
      ⟨2 * 3.14159265358979323846, 2 * 3.14159265358979323847⟩ 64).lo ≥
        18378770664093454835 / 10 ^ 19 - 1 / 2 ^ 60 ∧
      (FloatLib.Numerics.Enclosure.logInterval
        ⟨2 * 3.14159265358979323846, 2 * 3.14159265358979323847⟩ 64).hi ≤
        18378770664093454836 / 10 ^ 19 + 1 / 2 ^ 60 := by
    set_option maxRecDepth 100000 in decide +kernel
  have hx : (⟨2 * 3.14159265358979323846, 2 * 3.14159265358979323847⟩ :
      FloatLib.Numerics.RationalInterval).Contains (2 * Real.pi) := by
    have h1 := Real.pi_gt_d20
    have h2 := Real.pi_lt_d20
    unfold FloatLib.Numerics.RationalInterval.Contains
    constructor <;> push_cast <;> linarith only [h1, h2]
  have := FloatLib.Numerics.Enclosure.contains_logInterval (by norm_num) hx 64
  obtain ⟨c1, c2⟩ := hc
  have c1' : ((18378770664093454835 / 10 ^ 19 - 1 / 2 ^ 60 : ℚ) : ℝ) ≤ _ := Rat.cast_le.2 c1
  have c2' := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at c1' c2'
  exact ⟨c1'.trans this.1, this.2.trans c2'⟩

end Mathri.Real
