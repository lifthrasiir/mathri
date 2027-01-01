/-
The real-number part of `Mathri.Atan.sqvAsinK` and `sqvAcosK`: what `z + z·w·P(w)` lacks of `arcsin z` when `w` or `z`
carries the error of a rounding in any mode (`sqvA_core`, `sqvB_core`), and the correction of the square root
(`sqvCorr_spec`). The versions in round-to-nearest are in `Mathri.Atan.F64.P0.SqCore`.
-/
module

public import Mathri.Atan.F64.AnyMode.SqFn
public import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.P0.SqPoly
import Mathri.Atan.F64.P0.SqApprox
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.CoreW

@[expose] public section

namespace Mathri.Atan

open Mathri.Sinh Mathri.Atan.F64.P0.SqData Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem sqv_lip {v v' : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 4) (h0' : 0 ≤ v') (h1' : v' ≤ 1 / 4) :
    |v * hb sqP v - v' * hb sqP v'| ≤ 1 / 4 * |v - v'| := by
  have h := hb_lip (0 :: sqP) (b := 1 / 4) h0 (by norm_num; exact h1) h0' (by norm_num; exact h1')
  simp only [hb, Rat.cast_zero, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have : hbLip (0 :: sqP) (1 / 4) ≤ 1 / 4 := by
    simp only [hbLip, hbAbs, sqP, sqT]; norm_num
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

/-- **Below `1/2`**: `a + a·w·P(w)` against `arcsin a`, `w` the rounded `a²`. -/
theorem sqvA_core {a W : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 4)
    (hW : |W - a * a| ≤ 1 / 2 ^ 52 * |a * a| + 1 / 2 ^ 200) :
    |a + a * W * hb sqP W - Real.arcsin a| ≤ 32 / 10 / 2 ^ 57 * a := by
  have hap := sq_approx (z := a) (by rw [abs_of_nonneg ha0]; exact ha1)
  rw [abs_of_nonneg ha0, sq] at hap
  have ha2 : a * a ≤ 1 / 4 := by nlinarith only [ha0, ha1]
  have ha20 : 0 ≤ a * a := mul_self_nonneg a
  have hL := sqv_lip hW0 hW1 ha20 ha2
  have hWa : |W - a * a| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200 := by
    rw [abs_of_nonneg ha20] at hW; linarith only [hW, ha2]
  have hk : |a * (W * hb sqP W - a * a * hb sqP (a * a))| ≤ a * (1 / 4 * (1 / 2 ^ 54 + 1 / 2 ^ 200)) := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left (hL.trans (by linarith only [hWa])) ha0
  have e : a + a * W * hb sqP W - Real.arcsin a =
      -(Real.arcsin a - (a + a ^ 3 * hb sqP (a * a))) + a * (W * hb sqP W - a * a * hb sqP (a * a)) := by
    ring
  rw [e]
  have s := abs_add_le (-(Real.arcsin a - (a + a ^ 3 * hb sqP (a * a))))
    (a * (W * hb sqP W - a * a * hb sqP (a * a)))
  rw [abs_neg] at s
  linarith only [s, hap, hk, ha0]

theorem sqv_sqrt_facts {W : ℝ} (hW0 : 1 / 2 ^ 54 ≤ W) (hW1 : W ≤ 1 / 4) :
    √W * √W = W ∧ √W ≤ 1 / 2 ∧ 1 / 2 ^ 27 ≤ √W := by
  have hz0 := Real.sqrt_nonneg W
  have hz2 := Real.mul_self_sqrt (by linarith only [hW0] : (0 : ℝ) ≤ W)
  refine ⟨hz2, by nlinarith only [hz0, hz2, hW1], ?_⟩
  by_contra h
  push Not at h
  have := mul_lt_mul'' h h hz0 hz0
  nlinarith only [this, hz2, hW0]

/-- **From `1/2` up**: `2zh + cr + 2zh·w·P(w)` against `2·arcsin √w`, `cr` what `2zh` lacks of `2√w`. -/
theorem sqvB_core {W zh cr : ℝ} (hW0 : 1 / 2 ^ 54 ≤ W) (hW1 : W ≤ 1 / 4)
    (hc : |2 * zh + cr - 2 * √W| ≤ 1 / 2 ^ 90 * √W)
    (ezh' : |zh - √W| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 90) * √W) :
    |2 * zh + cr + 2 * zh * W * hb sqP W - 2 * Real.arcsin √W| ≤ 53 / 10 / 2 ^ 57 * √W := by
  obtain ⟨hz2, hz1, hz27⟩ := sqv_sqrt_facts hW0 hW1
  have hz0 := Real.sqrt_nonneg W
  set z := √W
  have hap := sq_approx (z := z) (by rw [abs_of_nonneg hz0]; exact hz1)
  rw [abs_of_nonneg hz0, sq, hz2] at hap
  have hP := sqP_le (by linarith only [hW0]) hW1
  have hWP : |W * hb sqP W| ≤ 1 / 4 * (19 / 100) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hW0])]
    exact mul_le_mul hW1 hP (abs_nonneg _) (by norm_num)
  have hrW : |2 * (zh - z) * (W * hb sqP W)| ≤ 2 * ((1 / 2 ^ 52 + 1 / 2 ^ 90) * z) * (1 / 4 * (19 / 100)) := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ezh' (by norm_num)) hWP (abs_nonneg _) (by positivity)
  have e : 2 * zh + cr + 2 * zh * W * hb sqP W - 2 * Real.arcsin z =
      (2 * zh + cr - 2 * z) - 2 * (Real.arcsin z - (z + z ^ 3 * hb sqP W)) + 2 * (zh - z) * (W * hb sqP W) := by
    have : z ^ 3 = z * W := by rw [← hz2]; ring
    rw [this]; ring
  rw [e]
  have s1 := abs_add_le ((2 * zh + cr - 2 * z) - 2 * (Real.arcsin z - (z + z ^ 3 * hb sqP W)))
    (2 * (zh - z) * (W * hb sqP W))
  have s2 := abs_sub (2 * zh + cr - 2 * z) (2 * (Real.arcsin z - (z + z ^ 3 * hb sqP W)))
  rw [abs_mul, abs_two] at s2
  linarith only [s1, s2, hc, hap, hrW, hz0]

private theorem pmul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The correction on relative errors: `θ` of `zh`, `p = d/w`, `k = h·z`, `c = cr/z`. -/
private theorem corr_rel {θ p k c : ℝ} (hθ : |θ| ≤ 1 / 2 ^ 51) (hp : |p + θ * (2 + θ)| ≤ 1 / 2 ^ 100)
    (hk : |k - 1| ≤ 1 / 2 ^ 49) (hc : |c - p * k| ≤ 1 / 2 ^ 100) : |c + 2 * θ| ≤ 1 / 2 ^ 95 := by
  have t := pmul hθ hθ
  have a1 : |θ * (2 + θ)| ≤ 1 / 2 ^ 51 * 3 := pmul hθ (by
    have := abs_le.1 hθ; rw [abs_le]; constructor <;> linarith only [this.1, this.2])
  have a2 : |p| ≤ 1 / 2 ^ 49 := by
    have := abs_sub (p + θ * (2 + θ)) (θ * (2 + θ)); rw [add_sub_cancel_right] at this
    linarith only [this, hp, a1]
  have a3 := pmul a2 hk
  have e : c + 2 * θ = (c - p * k) + p * (k - 1) + (p + θ * (2 + θ)) - θ * θ := by ring
  rw [e, abs_le]
  have b1 := abs_le.1 hc
  have b2 := abs_le.1 a3
  have b3 := abs_le.1 hp
  have b4 := abs_le.1 t
  constructor
  · linarith only [b1.1, b2.1, b3.1, b4.2]
  · linarith only [b1.2, b2.2, b3.2, b4.1]

private theorem eta_small : 2 * η ≤ 1 / 2 ^ 300 := by unfold η; norm_num

/-- **The square root and its correction** in any mode, for `2^-54 ≤ w ≤ 1/4`. -/
theorem sqvCorr_spec (m : Mode) {w : Binary64} (fw : Fin64 w) (h0 : 1 / 2 ^ 54 ≤ val w) (h1 : val w ≤ 1 / 4) :
    Fin64 (ExecFloat.Binary.sqrt w m) ∧ Fin64 (sqvCorr m w (ExecFloat.Binary.sqrt w m)) ∧
      1 / 2 ^ 28 ≤ val (ExecFloat.Binary.sqrt w m) ∧ val (ExecFloat.Binary.sqrt w m) ≤ 1 / 2 ∧
      |val (ExecFloat.Binary.sqrt w m) - √(val w)| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 90) * √(val w) ∧
      |2 * val (ExecFloat.Binary.sqrt w m) + val (sqvCorr m w (ExecFloat.Binary.sqrt w m)) - 2 * √(val w)| ≤
        1 / 2 ^ 90 * √(val w) ∧
      |val (sqvCorr m w (ExecFloat.Binary.sqrt w m))| ≤ 1 / 2 ^ 50 * val (ExecFloat.Binary.sqrt w m) := by
  obtain ⟨hz2, hz1, hz27⟩ := sqv_sqrt_facts h0 h1
  have hWp : 0 < val w := by linarith only [h0]
  have big : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u]; norm_num
  have hη := eta_small
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fz, vz⟩ := sqrtM_spec m fw hWp.le
  have ez := (sqrtM_err m fw hWp.le).2
  unfold sqvCorr
  set zh := ExecFloat.Binary.sqrt w m
  set z := √(val w)
  have hz0 : 0 < z := by linarith only [hz27]
  rw [hu, abs_of_pos hz0] at ez
  have gh : OnGrid (1 / 2 : ℝ) := by
    have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have zh1 : val zh ≤ 1 / 2 := by
    rw [vz, ← roundAtM_of_onGrid m gh]; exact Model.roundAt_mono fmt hz1 m
  have ez' : |val zh - z| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 90) * z := by linarith only [ez, hη, hz27]
  have b := abs_le.1 ez'
  have zh0 : 99 / 100 * z ≤ val zh := by linarith only [b.1, hz0]
  have zhp : |val zh| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [zh0, zh1, hz0]
  -- the relative error of `zh`
  obtain ⟨θ, hθ⟩ : ∃ θ, val zh = z * (1 + θ) := ⟨val zh / z - 1, by field_simp; ring⟩
  have hθ1 : |θ| ≤ 1 / 2 ^ 51 := by
    have : |z * θ| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 90) * z := by rw [show z * θ = val zh - z by rw [hθ]; ring]; exact ez'
    rw [abs_mul, abs_of_pos hz0] at this
    have := le_of_mul_le_mul_left (this.trans (le_of_eq (mul_comm _ _))) hz0
    linarith only [this]
  have bθ := abs_le.1 hθ1
  -- `q`
  have hq : |val (d64 wOne64) / val w| ≤ 2 ^ 54 := by
    rw [v1, abs_of_pos (by positivity), div_le_iff₀ hWp]; linarith only [h0]
  obtain ⟨fq, eq⟩ := divM_err m f1 fw hWp.ne' (hq.trans (le_trans (by norm_num) big))
  rw [v1] at eq hq
  rw [hu] at eq
  set q := ExecFloat.Binary.div (d64 wOne64) w m
  have q1 : |val q| ≤ 2 ^ 55 := by
    have := abs_le_of_sub eq; linarith only [this, hq, hη]
  have q2 : |val q * val w - 1| ≤ 1 / 2 ^ 51 := by
    have e : val q * val w - 1 = (val q - 1 / val w) * val w := by field_simp
    rw [e, abs_mul, abs_of_pos hWp]
    have := mul_le_mul_of_nonneg_right eq hWp.le
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / val w), add_mul, mul_assoc,
      show 1 / val w * val w = 1 by field_simp] at this
    have k := mul_le_mul hη h1 hWp.le (by norm_num)
    linarith only [this, k]
  -- `d`
  have D1 : -val zh * val zh + val w = -(val w * (θ * (2 + θ))) := by rw [hθ, ← hz2]; ring
  have t2 : |θ * (2 + θ)| ≤ 1 / 2 ^ 51 * 3 := pmul hθ1 (by
    rw [abs_le]; constructor <;> linarith only [bθ.1, bθ.2])
  have D2 : |-val zh * val zh + val w| ≤ 1 := by
    rw [D1, abs_neg, abs_mul, abs_of_pos hWp]
    have := mul_le_mul h1 t2 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fd, vd⟩ := fmaM_val m (neg_fin fz) fz fw (by
    rw [val_neg fz]; exact D2.trans (le_trans (by norm_num) big))
  have ed := roundAtM_err m (-val zh * val zh + val w)
  rw [val_neg fz] at vd
  rw [← vd] at ed
  rw [hu] at ed
  set d := ExecFloat.Binary.fma (-zh) zh w m
  have d1 : |val d| ≤ 2 := by
    have := abs_le_of_sub ed; linarith only [this, D2, hη]
  have p1 : |val d / val w + θ * (2 + θ)| ≤ 1 / 2 ^ 100 := by
    have e : val d / val w + θ * (2 + θ) = (val d - (-val zh * val zh + val w)) / val w := by
      rw [D1]; field_simp; ring
    rw [e, abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
    refine ed.trans ?_
    rw [D1, abs_neg, abs_mul, abs_of_pos hWp]
    have := mul_le_mul_of_nonneg_left t2 hWp.le
    linarith only [this, hη, h0]
  -- `h`
  have hzq : |val zh * val q| ≤ 2 ^ 56 := (pmul zhp q1).trans (by norm_num)
  obtain ⟨fh, eh⟩ := mulM_err m fz fq (hzq.trans (le_trans (by norm_num) big))
  rw [hu] at eh
  set h := ExecFloat.Binary.mul zh q m
  have h2 : |val h| ≤ 2 ^ 57 := by
    have := abs_le_of_sub eh; linarith only [this, hzq, hη]
  have hzqz : |val zh * val q * z - 1| ≤ 11 / 10 / 2 ^ 50 := by
    have e : val zh * val q * z - 1 = (val q * val w - 1) * (1 + θ) + θ := by rw [hθ, ← hz2]; ring
    rw [e]
    have a := pmul q2 (show |1 + θ| ≤ 1 + 1 / 2 ^ 51 by
      rw [abs_le]; constructor <;> linarith only [bθ.1, bθ.2])
    have s := abs_add_le ((val q * val w - 1) * (1 + θ)) θ
    exact s.trans ((add_le_add a hθ1).trans (by norm_num))
  have k1 : |val h * z - 1| ≤ 1 / 2 ^ 49 := by
    have e : val h * z - 1 = (val h - val zh * val q) * z + (val zh * val q * z - 1) := by ring
    have n1 : |val zh * val q| * z ≤ 2 := by
      have := abs_le_of_sub hzqz; rw [abs_mul, abs_of_pos hz0, abs_one] at this; linarith only [this]
    have n2 : |(val h - val zh * val q) * z| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 300 := by
      rw [abs_mul, abs_of_pos hz0]
      have a := mul_le_mul_of_nonneg_right eh hz0.le
      have a' := mul_le_mul hη hz1 hz0.le (by norm_num)
      linarith only [a, a', n1]
    rw [e]
    have s := abs_add_le ((val h - val zh * val q) * z) (val zh * val q * z - 1)
    refine s.trans ((add_le_add n2 hzqz).trans (by norm_num))
  -- `cr`
  obtain ⟨fc, ec⟩ := mulM_err m fd fh ((pmul d1 h2).trans (le_trans (by norm_num) big))
  rw [hu] at ec
  set c := ExecFloat.Binary.mul d h m
  have hdh : val d * val h / z = val d / val w * (val h * z) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hz0.ne' hWp.ne', ← hz2]; ring
  have c1 : |val c / z - val d / val w * (val h * z)| ≤ 1 / 2 ^ 100 := by
    have pb : |val d / val w| ≤ 32 / 10 / 2 ^ 51 := by
      have := abs_sub (val d / val w + θ * (2 + θ)) (θ * (2 + θ)); rw [add_sub_cancel_right] at this
      linarith only [this, p1, t2]
    have kb : |val h * z| ≤ 2 := by
      have := abs_le_of_sub k1; rw [abs_one] at this; linarith only [this]
    have pk := pmul pb kb
    have e : val c / z - val d / val w * (val h * z) = (val c - val d * val h) / z := by rw [← hdh]; ring
    have e2 : |val d * val h| = |val d / val w * (val h * z)| * z := by
      rw [← hdh, abs_div, abs_of_pos hz0]; field_simp
    rw [e, abs_div, abs_of_pos hz0, div_le_iff₀ hz0]
    rw [e2] at ec
    have := mul_le_mul_of_nonneg_right pk hz0.le
    linarith only [ec, this, hη, hz27]
  have key := corr_rel hθ1 p1 k1 c1
  have fin : |2 * val zh + val c - 2 * z| ≤ 1 / 2 ^ 95 * z := by
    have e : 2 * val zh + val c - 2 * z = z * (val c / z + 2 * θ) := by rw [hθ]; field_simp; ring
    rw [e, abs_mul, abs_of_pos hz0, mul_comm]
    exact mul_le_mul_of_nonneg_right key hz0.le
  refine ⟨fz, fc, by linarith only [zh0, hz27], zh1, ez', fin.trans (by linarith only [hz0]), ?_⟩
  have f := abs_le.1 fin
  rw [abs_le]; constructor <;> linarith only [f.1, f.2, b.1, b.2, zh0, hz0]

end Mathri.Atan
