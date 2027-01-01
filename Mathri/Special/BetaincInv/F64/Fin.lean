/-
The last sum of a step (`fin_ok`): `z + z(1-z)(t + (1/2 - z)t²)` is the point `mv z t`, rounded once but for `2^-60` of it; and what the rounding adds to a
relative error (`round_enc`).
-/
module

public import Mathri.Special.BetaincInv.F64.Goal
public import Mathri.Special.BetaincInv.Root2
import Mathri.Special.GammaIncInv.F64.Wt
import Mathri.F64.Word
import Mathri.F64.Interval
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv
open Mathri.Special.GammaIncInv.F64 (Wt Wok)

/-- The rounding of a number near `X`: half an ulp of `X`, or a whole one if it passes a power of two. -/
theorem round_enc {S X K : ℝ} (X0 : 0 < X) (hK : K ≤ 699 / 100) (h : |S - X| ≤ K / 2 ^ 53 * X) :
    |Model.roundAt fmt S - X| ≤ 8 * ulp X ∧ (Model.roundAt fmt S < X → |Model.roundAt fmt S - X| ≤ 15 / 2 * ulp X) := by
  have u0 := ulp_pos64 X
  have U : 1 / 2 ^ 53 * X ≤ ulp X := by
    have := ulp_ge X
    rw [abs_of_pos X0] at this
    exact le_trans (le_of_eq (by norm_num)) this
  have h1 : |S - X| ≤ 699 / 100 * ulp X := by
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ 1 / 2 ^ 53 * X)
    linarith only [this, U]
  have R : |Model.roundAt fmt S - S| ≤ ulp S / 2 := Model.abs_roundAt_sub_le fmt S
  have T : |Model.roundAt fmt S - X| ≤ |Model.roundAt fmt S - S| + |S - X| := abs_sub_le _ _ _
  by_cases c : ulp S ≤ ulp X
  · exact ⟨by linarith only [T, R, h1, c, u0], fun _ => by linarith only [T, R, h1, c, u0]⟩
  · obtain ⟨m, m0, e, m1, -⟩ := ulp_spec X
    have S0 : 0 < S := by
      have k : K / 2 ^ 53 ≤ 1 / 2 := by linarith only [hK]
      have := h.trans (mul_le_mul_of_nonneg_right k X0.le)
      linarith only [(abs_le.1 this).1, X0]
    rw [abs_of_pos X0] at m1
    -- `X < 2^(m+53) ≤ S < 2^(m+54)`
    have s1 : (2 : ℝ) ^ (m + 53) ≤ S := by
      by_contra n
      refine c ?_
      rw [e]
      have := ulp_le_of_lt S0.ne' (E := m + 53) (by omega) (by rw [abs_of_pos S0]; exact not_le.1 n)
      rwa [add_sub_cancel_right] at this
    have p : (0 : ℝ) < 2 ^ m := by positivity
    have e53 : (2 : ℝ) ^ (m + 53) = 2 ^ m * 2 ^ 53 := by rw [zpow_add₀ (by norm_num)]; norm_num
    have s2 : S < 2 ^ (m + 54) := by
      have e54 : (2 : ℝ) ^ (m + 54) = 2 ^ m * 2 ^ 54 := by rw [zpow_add₀ (by norm_num)]; norm_num
      rw [e54]; rw [e] at h1; rw [e53] at m1
      linarith only [(abs_le.1 h1).2, m1, p]
    have s3 : ulp S ≤ 2 * ulp X := by
      have := ulp_le_of_lt S0.ne' (E := m + 54) (by omega) (by rw [abs_of_pos S0]; exact s2)
      rw [e]
      refine this.trans (le_of_eq ?_)
      rw [show m + 54 - 53 = 1 + m by ring, zpow_add₀ (by norm_num)]; norm_num
    refine ⟨by linarith only [T, R, h1, s3, u0], fun n => ?_⟩
    exfalso
    have g : OnGrid ((2 : ℝ) ^ (m + 53)) := ⟨1, m + 53, by push_cast; ring, by norm_num, by omega⟩
    have := Model.roundAt_mono fmt s1
    rw [roundAt_of_onGrid g] at this
    linarith only [this, n, m1]

private theorem c1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); push_cast at this; exact this
private theorem ch : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
  have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this

/-- A product, with the error of the least numbers. -/
theorem mul_fine {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : |val x * val y| ≤ 2 ^ 1000) :
    Fin64 (x * y) ∧ |val (x * y) - val x * val y| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1075 := by
  obtain ⟨f, v, -⟩ := op_mul fx fy h
  refine ⟨f, ?_⟩
  rw [v]
  have := roundAt_err (val x * val y)
  rw [show (u : ℝ) = 1 / 2 ^ 53 from u_val, show (η : ℝ) = 1 / 2 ^ 1075 by unfold η; norm_num] at this
  exact this

/-- The factor of `z(1-z)`. -/
private theorem inner {z t : Binary64} (fz : Fin64 z) (ft : Fin64 t) (z0 : 0 ≤ val z) (z1 : val z ≤ 1) (t1 : |val t| ≤ 1 / 2 ^ 20) :
    Wt (|val t| + 1 / 2 ^ 900) 2 (2 / 2 ^ 53) (t + ((d64 0x3fe0000000000000 * ((d64 0x3ff0000000000000 - z) - z)) * (t * t)))
      (val t + 1 / 2 * (1 - val z - val z) * (val t * val t)) := by
  have o1 : Wok (1 : ℝ) := ⟨by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  obtain ⟨W, hW⟩ : ∃ W, W = |val t| + 1 / 2 ^ 900 := ⟨_, rfl⟩
  rw [← hW]
  have a0 := abs_nonneg (val t)
  have wo : Wok W := by
    refine ⟨?_, ?_⟩
    · have : (1 : ℝ) / 2 ^ 930 ≤ 1 / 2 ^ 900 := by norm_num
      linarith only [this, hW, a0]
    · have : (1 : ℝ) / 2 ^ 20 + 1 / 2 ^ 900 ≤ 2 ^ 480 := by norm_num
      linarith only [this, hW, t1]
  have W0 := wo.pos
  have w1 : Wt 1 1 0 (d64 0x3ff0000000000000) 1 := ⟨c1.1, by norm_num, by rw [c1.2]; norm_num⟩
  have wh : Wt 1 (1 / 2) 0 (d64 0x3fe0000000000000) (1 / 2) := ⟨ch.1, by norm_num, by rw [ch.2]; norm_num⟩
  have wz : Wt 1 1 0 z (val z) := .of fz (by rw [abs_of_nonneg z0]; linarith only [z1])
  have a := (w1.sub wz o1 (m' := 2) (e' := 3 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)).sub wz o1 (m' := 3) (e' := 7 / 2 ^ 53)
    (by norm_num) (by norm_num) (by norm_num)
  have b := wh.mul a one_pos one_pos (by rw [one_mul]; exact o1) (m' := 3 / 2) (e' := 6 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  have ta : Wt 1 (1 / 2 ^ 20) 0 t (val t) := .of ft (by rw [mul_one]; exact t1)
  have tb : Wt W 1 0 t (val t) := .of ft (by linarith only [hW, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 900)])
  have c := ta.mul tb one_pos W0 (by rw [one_mul]; exact wo) (m' := 1 / 2 ^ 20) (e' := 1 / 2 ^ 69) (by norm_num) (by norm_num) (by norm_num)
  have d := b.mul c (by norm_num) (by rw [one_mul]; exact W0) (by rw [one_mul, one_mul, one_mul]; exact wo) (m' := 1 / 2 ^ 19) (e' := 1 / 2 ^ 67)
    (by norm_num) (by norm_num) (by norm_num)
  rw [one_mul, one_mul, one_mul] at d
  exact tb.add d wo (by norm_num) (by norm_num) (by norm_num)

/-- **The last sum**: rounded once, but for `2^-60 z`. -/
theorem fin_ok (f : Bool) {z t : Binary64} (fz : Fin64 z) (ft : Fin64 t) (z0 : 1 / 2 ^ 1000 ≤ val z) (z1 : val z ≤ 3 / 4) (t1 : |val t| ≤ 1 / 2 ^ 20) :
    Fin64 (finT f z t) ∧ ∃ S, val (finT f z t) = Model.roundAt fmt S ∧ |S - mv (val z) (val t)| ≤ 1 / 2 ^ 60 * val z := by
  have p0 : 0 < val z := lt_of_lt_of_le (by positivity) z0
  have w0 : 0 < 1 - val z := by linarith only [z1]
  obtain ⟨fi, si, ei⟩ := inner fz ft p0.le (by linarith only [z1]) t1
  unfold finT
  generalize (t + ((d64 0x3fe0000000000000 * ((d64 0x3ff0000000000000 - z) - z)) * (t * t))) = T at *
  obtain ⟨T0, hT0⟩ : ∃ T0, T0 = val t + 1 / 2 * (1 - val z - val z) * (val t * val t) := ⟨_, rfl⟩
  rw [← hT0] at si ei
  have W1 : |val t| + 1 / 2 ^ 900 ≤ 1 / 2 ^ 19 := by
    have : (1 : ℝ) / 2 ^ 20 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 19 := by norm_num
    linarith only [this, t1]
  have s1 : |T0| ≤ 1 / 2 ^ 18 := by linarith only [si, W1]
  have e1 : |val T - T0| ≤ 1 / 2 ^ 71 := by
    have := mul_le_mul_of_nonneg_left W1 (by positivity : (0 : ℝ) ≤ 2 / 2 ^ 53)
    exact ei.trans (this.trans (by norm_num))
  have s2 : |val T| ≤ 1 / 2 ^ 17 := by
    have := abs_sub_abs_le_abs_sub (val T) T0
    linarith only [this, e1, s1]
  obtain ⟨fy, vy⟩ := subN c1.1 fz (X := 1) (Y := val z) (ex := 0) (ey := 0) (A := 1) (by rw [c1.2]; norm_num) (by norm_num) (by rw [abs_of_pos w0]; linarith only [p0]) (by norm_num)
  generalize (d64 0x3ff0000000000000 - z) = y at *
  have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  have vy' : |val y - (1 - val z)| ≤ 1 / 2 ^ 52 := by linarith only [vy, n1]
  have y1 : |val y| ≤ 101 / 100 := by
    have := abs_le.1 vy'
    have n2 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 100 := by norm_num
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, w0, p0, n2]
  have az := abs_of_pos p0
  have q1 : |val z * val y| ≤ 101 / 100 * val z := by
    rw [abs_mul, az, mul_comm]; exact mul_le_mul_of_nonneg_right y1 p0.le
  have m75 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 75 * val z := by
    have := mul_le_mul_of_nonneg_left z0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 75)
    exact le_trans (le_of_eq (by rw [div_mul_div_comm, one_mul, ← pow_add])) this
  obtain ⟨fc, ec⟩ := mul_fine fz fy (q1.trans (by have : (101 : ℝ) / 100 ≤ 2 ^ 1000 := by norm_num
                                                  linarith only [z1, this]))
  generalize z * y = c at *
  have c2 : |val c - val z * (1 - val z)| ≤ 1 / 2 ^ 50 * val z := by
    have a : |val z * val y - val z * (1 - val z)| ≤ 1 / 2 ^ 52 * val z := by
      rw [← mul_sub, abs_mul, az, mul_comm]; exact mul_le_mul_of_nonneg_right vy' p0.le
    have := abs_sub_le (val c) (val z * val y) (val z * (1 - val z))
    linarith only [this, a, ec, q1, m75, p0]
  have c3 : |val c| ≤ 2 * val z := by
    have a := abs_sub_abs_le_abs_sub (val c) (val z * (1 - val z))
    have b : |val z * (1 - val z)| ≤ val z := by
      rw [abs_mul, az, abs_of_pos w0]; exact mul_le_of_le_one_right p0.le (by linarith only [p0])
    linarith only [a, b, c2, p0]
  have q2 : |val c * val T| ≤ 1 / 2 ^ 16 * val z := by
    rw [abs_mul]
    refine (mul_le_mul c3 s2 (abs_nonneg _) (by linarith only [p0])).trans (le_of_eq (by ring))
  obtain ⟨fp, ep⟩ := mul_fine fc fi (q2.trans (by have : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
                                                  linarith only [z1, this, p0]))
  generalize c * T = p at *
  have r1 : |val c * val T - val z * (1 - val z) * T0| ≤ 1 / 2 ^ 66 * val z := by
    rw [show val c * val T - val z * (1 - val z) * T0 = (val c - val z * (1 - val z)) * val T + val z * (1 - val z) * (val T - T0) by ring]
    have a : |(val c - val z * (1 - val z)) * val T| ≤ 1 / 2 ^ 50 * val z * (1 / 2 ^ 17) := by
      rw [abs_mul]; exact mul_le_mul c2 s2 (abs_nonneg _) (by positivity)
    have b : |val z * (1 - val z) * (val T - T0)| ≤ val z * (1 / 2 ^ 71) := by
      rw [abs_mul, abs_mul, az, abs_of_pos w0]
      exact mul_le_mul (mul_le_of_le_one_right p0.le (by linarith only [p0])) e1 (abs_nonneg _) p0.le
    have := abs_add_le ((val c - val z * (1 - val z)) * val T) (val z * (1 - val z) * (val T - T0))
    linarith only [this, a, b, p0]
  have p1 : |val p| ≤ 1 / 2 ^ 15 * val z := by
    have := abs_sub_abs_le_abs_sub (val p) (val c * val T)
    linarith only [this, ep, q2, m75, p0]
  obtain ⟨fo, vo, -⟩ := op_add fz fp (by
    have := abs_add_le (val z) (val p)
    have h : (2 : ℝ) ≤ 2 ^ 1000 := by norm_num
    linarith only [this, p1, z1, az, h])
  refine ⟨fo, _, vo, ?_⟩
  have M := mv_taylor p0 (by linarith only [z1]) (t := val t) (t1.trans (by norm_num))
  rw [show val t + (1 - 2 * val z) * val t ^ 2 / 2 = T0 by rw [hT0]; ring] at M
  have M2 : val z * (1 - val z) * (3 / 10 * |val t| ^ 3) ≤ 3 / 10 * (1 / 2 ^ 60) * val z := by
    have a := pow_le_pow_left₀ (abs_nonneg (val t)) t1 3
    have e : ((1 : ℝ) / 2 ^ 20) ^ 3 = 1 / 2 ^ 60 := by norm_num
    rw [e] at a
    have b : val z * (1 - val z) ≤ val z := mul_le_of_le_one_right p0.le (by linarith only [p0])
    have := mul_le_mul b (mul_le_mul_of_nonneg_left a (by norm_num : (0 : ℝ) ≤ 3 / 10)) (by positivity) p0.le
    linarith only [this]
  have M := abs_le.1 (M.trans M2)
  have ep := abs_le.1 ep
  have r1 := abs_le.1 r1
  rw [abs_le]; constructor <;> linarith only [M.1, M.2, ep.1, ep.2, r1.1, r1.2, q2, m75, p0]

end Mathri.Special.BetaincInv.F64
