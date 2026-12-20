/-
The overflow of the binary32 `lgamma` (docs/lgamma.md). With `x₀ = 0x1.895f1cp121` and its
predecessor `x₁ = 0x1.895f1ap121`, from Stirling's series (`Mathri.Lgamma.logGamma_near`),
FloatLib's interval logarithm and the growth of `Γ` on `[2, ∞)`:

* `lgam_le_top`: up to `x₁`, `log Γ(x) ≤ maxR - 2^102` (Stirling's path stays finite);
* `lgam_ovf`: from `x₀` on, `log Γ(x) > 2^128 - 2^103`, the overflow threshold.
-/
module

public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F32.Stir
import FloatLib.Numerics.Enclosure.Elementary.Image

@[expose] public section

namespace Mathri.Lgamma

set_option exponentiation.threshold 2000

/-- `x₁` and `x₀`. -/
def q1 : ℚ := 0x1895f1a * 2 ^ 97
def q0 : ℚ := 0x1895f1c * 2 ^ 97

/-! ## The logarithm at `x₁` and `x₀` -/

private theorem log_mem {q lo hi : ℚ} (hq : 0 < q)
    (h : lo ≤ (FloatLib.Numerics.Enclosure.logInterval ⟨q, q⟩ 64).lo ∧
      (FloatLib.Numerics.Enclosure.logInterval ⟨q, q⟩ 64).hi ≤ hi) :
    (lo : ℝ) ≤ Real.log q ∧ Real.log q ≤ hi := by
  have hx : (⟨q, q⟩ : FloatLib.Numerics.RationalInterval).Contains (q : ℝ) := by
    unfold FloatLib.Numerics.RationalInterval.Contains; exact ⟨le_rfl, le_rfl⟩
  have := FloatLib.Numerics.Enclosure.contains_logInterval hq hx 64
  obtain ⟨c1, c2⟩ := h
  exact ⟨((Rat.cast_le (K := ℝ)).2 c1).trans this.1, this.2.trans ((Rat.cast_le (K := ℝ)).2 c2)⟩

private theorem L1 : Real.log (q1 : ℝ) ≤ (84300385837051426343 / 10 ^ 18 : ℚ) :=
  (log_mem (lo := 0) (by norm_num [q1]) (by unfold q1; decide +kernel)).2

private theorem L0 : ((84300385914630960395 / 10 ^ 18 : ℚ) : ℝ) ≤ Real.log (q0 : ℝ) :=
  (log_mem (hi := 100) (by norm_num [q0]) (by unfold q0; decide +kernel)).1

private theorem maxR_eq : F32.maxR = 2 ^ 128 - 2 ^ 104 := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-! ## `log Γ` near the overflow -/

private theorem lgam_pos {X : ℝ} (h : 2 ≤ X) : lgam X = Real.log (Real.Gamma X) := by
  unfold lgam; rw [abs_of_pos (Real.Gamma_pos_of_pos (by linarith only [h]))]

private theorem gamma_mono {X Y : ℝ} (hX : 2 ≤ X) (hXY : X ≤ Y) :
    Real.log (Real.Gamma X) ≤ Real.log (Real.Gamma Y) :=
  Real.log_le_log (Real.Gamma_pos_of_pos (by linarith only [hX]))
    (Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 hX)
      (Set.mem_Ici.2 (hX.trans hXY)) hXY)

/-- **Up to `x₁`**: `log Γ(x) ≤ maxR - 2^102`. -/
theorem lgam_le_top {X : ℝ} (h35 : 35 ≤ X) (hX : X ≤ (q1 : ℝ)) : lgam X ≤ F32.maxR - 2 ^ 102 := by
  rw [lgam_pos (by linarith only [h35]), maxR_eq]
  refine (gamma_mono (by linarith only [h35]) hX).trans ?_
  have hq : (35 : ℝ) ≤ q1 := by norm_num [q1]
  refine (logGamma_near hq).2.trans ?_
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right L1 1)
    (show (0 : ℝ) ≤ (q1 : ℝ) - 1 / 2 by linarith only [hq])
  have : ((q1 : ℝ) - 1 / 2) * (((84300385837051426343 / 10 ^ 18 : ℚ) : ℝ) - 1) + 2 ≤
      2 ^ 128 - 2 ^ 104 - 2 ^ 102 := by norm_num [q1]
  linarith only [hm, this]

/-- **From `x₀` on**: above the overflow threshold. -/
theorem lgam_ovf {X : ℝ} (hX : (q0 : ℝ) ≤ X) : 2 ^ 128 - 2 ^ 103 < lgam X := by
  have hq : (35 : ℝ) ≤ q0 := by norm_num [q0]
  rw [lgam_pos (by linarith only [hq, hX])]
  refine lt_of_lt_of_le ?_ (gamma_mono (by linarith only [hq]) hX)
  refine lt_of_lt_of_le ?_ (logGamma_near hq).1
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right L0 1)
    (show (0 : ℝ) ≤ (q0 : ℝ) - 1 / 2 by linarith only [hq])
  have : (2 : ℝ) ^ 128 - 2 ^ 103 <
      ((q0 : ℝ) - 1 / 2) * (((84300385914630960395 / 10 ^ 18 : ℚ) : ℝ) - 1) := by norm_num [q0]
  linarith only [hm, this]

end Mathri.Lgamma
