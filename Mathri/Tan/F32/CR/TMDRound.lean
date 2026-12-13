/-
A checked lane of the binary32 `tan` TMD proof decides its input: `V ± b` round alike when the
lane encloses `2^P·2^(150-Eo)·V` and `b ≤ V·tfK/2^60` (`tf_round`).
-/
module

public import Mathri.Tan.F32.CR.TMDTile
public import Mathri.F32.RoundScale

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo

set_option maxRecDepth 20000

/-- The margin of a lane bounds `2^P·2^(150-Eo)·b`. -/
private theorem tf_margin {E Eo hi : ℕ} {X b : ℝ} (hhi : (hi : ℝ) < 2 ^ (tfP + 2))
    (hXhi : 2 ^ tfP * X ≤ hi) (hb : b ≤ X * (tfK E Eo / 2 ^ 60)) :
    2 ^ tfP * b ≤ (cdiv (2 ^ (tfP + 2) * tfK E Eo) (2 ^ tfM) : ℕ) := by
  have hK : (0 : ℝ) ≤ tfK E Eo / 2 ^ 60 := by positivity
  have hM : ((2 ^ tfM : ℕ) : ℝ) = 2 ^ 60 := by rw [show tfM = 60 from rfl]; norm_num
  refine le_trans ?_ (le_cdiv_real _ _ (Nat.two_pow_pos _))
  rw [hM]
  push_cast
  calc 2 ^ tfP * b ≤ 2 ^ tfP * (X * (tfK E Eo / 2 ^ 60)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (2 ^ tfP * X) * (tfK E Eo / 2 ^ 60) := by ring
    _ ≤ 2 ^ (tfP + 2) * (tfK E Eo / 2 ^ 60) :=
        mul_le_mul_of_nonneg_right (hXhi.trans hhi.le) hK
    _ = 2 ^ (tfP + 2) * tfK E Eo / 2 ^ 60 := by ring

/-- **A checked lane decides its input**: `V ± b` round alike. -/
theorem tf_round {E Eo lo hi : ℕ} {V b : ℝ}
    (hok : LaneOK false tfP (min Eo 150) lo hi (cdiv (2 ^ (tfP + 2) * tfK E Eo) (2 ^ tfM)))
    (hK : tfK E Eo ≤ 2 ^ 33)
    (hlo : (lo : ℝ) ≤ 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V))
    (hhi : 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V) ≤ hi)
    (hb0 : 0 ≤ b) (hb : b ≤ V * (tfK E Eo / 2 ^ 60)) :
    Model.roundAt fmt (V - b) = Model.roundAt fmt (V + b) := by
  have hP26 : 26 ≤ tfP := by decide
  have hs := two_zpow_pos' ((150 : ℤ) - Eo)
  have hlo1 : (2 : ℝ) ^ (tfP - 1) ≤ lo := by exact_mod_cast hok.lo_ge
  have hhi1 : (hi : ℝ) < 2 ^ (tfP + 2) := by exact_mod_cast hok.hi_lt
  have hV : 0 < V := by
    have : (0 : ℝ) < 2 ^ tfP * (2 ^ ((150 : ℤ) - Eo) * V) := lt_of_lt_of_le (by positivity) (hlo1.trans hlo)
    exact pos_of_mul_pos_right (pos_of_mul_pos_right this (by positivity)) hs.le
  have hK' : (tfK E Eo : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 27 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (tfK E Eo : ℝ) ≤ 2 ^ 33 := by exact_mod_cast hK
    calc (tfK E Eo : ℝ) * 2 ^ 27 ≤ 2 ^ 33 * 2 ^ 27 := by gcongr
      _ = 2 ^ 60 := by norm_num
  -- the margin and the bound of the scaled `b`
  have hmg := tf_margin (E := E) (Eo := Eo) (X := 2 ^ ((150 : ℤ) - Eo) * V)
    (b := 2 ^ ((150 : ℤ) - Eo) * b) hhi1 hhi (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hs.le)
  rcases le_or_gt Eo 150 with hE | hE
  · have hm : min Eo 150 = Eo := min_eq_left hE
    rw [hm] at hok
    have e : ∀ Y : ℝ, 2 ^ ((150 : ℤ) - Eo) * Y = Y / 2 ^ ((Eo : ℤ) - 150) := fun Y => by
      rw [div_eq_mul_inv, ← zpow_neg, mul_comm]; congr 2; ring
    rw [e] at hlo hhi hmg
    refine good_of_lane27 hok hP26 hlo hhi hb0 hmg (hb.trans ?_)
    calc V * (tfK E Eo / 2 ^ 60) ≤ V * (1 / 2 ^ 27) := mul_le_mul_of_nonneg_left hK' hV.le
      _ = V / 2 ^ 27 := by ring
  · have hm : min Eo 150 = 150 := min_eq_right hE.le
    rw [hm] at hok
    set s : ℝ := 2 ^ ((150 : ℤ) - Eo)
    have hsV : (1 : ℝ) / 2 ≤ s * V := by
      have : (2 : ℝ) ^ (tfP - 1) ≤ 2 ^ tfP * (s * V) := hlo1.trans hlo
      rw [show (2 : ℝ) ^ tfP = 2 ^ (tfP - 1) * 2 by rw [← pow_succ]; congr 1] at this
      nlinarith only [this, show (0 : ℝ) < 2 ^ (tfP - 1) by positivity]
    have e : ∀ Y : ℝ, Y = Y / 2 ^ (((150 : ℕ) : ℤ) - 150) := fun Y => by norm_num
    rw [e (s * V)] at hlo hhi
    rw [e (s * b)] at hmg
    have r := good_of_lane27 hok hP26 hlo hhi (by positivity) hmg (by
      calc s * b ≤ s * (V * (tfK E Eo / 2 ^ 60)) := mul_le_mul_of_nonneg_left hb hs.le
        _ ≤ s * (V * (1 / 2 ^ 27)) := by gcongr
        _ = s * V / 2 ^ 27 := by ring)
    -- scale back by `2^(Eo - 150)`
    have hsb : s * b ≤ s * V / 4 := by
      calc s * b ≤ s * (V * (tfK E Eo / 2 ^ 60)) := mul_le_mul_of_nonneg_left hb hs.le
        _ ≤ s * (V * (1 / 2 ^ 27)) := by gcongr
        _ ≤ s * V / 4 := by
          have : 0 ≤ s * V := by positivity
          rw [mul_one_div, ← mul_div_assoc]
          exact div_le_div_of_nonneg_left this (by norm_num) (by norm_num)
    have hsb0 : 0 ≤ s * b := by positivity
    have h126 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 4 := by
      rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have key : ∀ z : ℝ, s * V / 2 ≤ z → Model.roundAt fmt (z * 2 ^ ((Eo : ℤ) - 150)) =
        Model.roundAt fmt z * 2 ^ ((Eo : ℤ) - 150) := fun z hz => by
      have hz0 : (2 : ℝ) ^ (-126 : ℤ) ≤ |z| := by
        rw [abs_of_nonneg (by linarith only [hz, hsV])]; exact h126.trans (by linarith only [hz, hsV])
      refine roundAt_mul_two_zpow _ hz0 ?_
      rw [abs_mul, abs_of_pos (two_zpow_pos' _)]
      have : (1 : ℝ) ≤ 2 ^ ((Eo : ℤ) - 150) := one_le_zpow₀ (by norm_num) (by omega)
      nlinarith only [hz0, this, abs_nonneg z]
    have hss : s * 2 ^ ((Eo : ℤ) - 150) = 1 := by
      simp only [s]; rw [← zpow_add₀ (by norm_num)]; norm_num
    have e1 : V - b = (s * V - s * b) * 2 ^ ((Eo : ℤ) - 150) := by
      rw [sub_mul, mul_comm s V, mul_comm s b, mul_assoc, mul_assoc, hss]; ring
    have e2 : V + b = (s * V + s * b) * 2 ^ ((Eo : ℤ) - 150) := by
      rw [add_mul, mul_comm s V, mul_comm s b, mul_assoc, mul_assoc, hss]; ring
    rw [e1, e2, key _ (by linarith only [hsb, hsV]), key _ (by linarith only [hsb0, hsV]), r]

end Mathri.F32
