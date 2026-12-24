/-
The tiny path of the lgamma fast model (`lgFastTiny`, `|x| < 2^-56`): `-log |x| - γx` within
`2^-66·|log |Γ(x)||`, `lgFastTiny_spec`.
-/
module

public import Mathri.Lgamma.F64.CR.FastPCell
import Mathri.Lgamma.F64.CR.FastCell
import Mathri.Lgamma.F64.CR.FastLn
import Mathri.F64.Abs
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

private theorem fw0 : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
  have := val_sub_word (n := 0) (by norm_num)
  exact ⟨this.1, by rw [fw, this.2]; simp⟩

private theorem two54 : Fin64 (fw 0x4350000000000000) ∧ val (fw 0x4350000000000000) = 2 ^ 54 := by
  have := of_decodes (w := 0x4350000000000000) (q := 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [fw, this.2]; norm_num⟩

private theorem log2_bd : (69 : ℝ) / 100 ≤ Real.log 2 ∧ Real.log 2 ≤ 694 / 1000 := by
  constructor <;> linarith only [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem log_pow2_le {y : ℝ} {n : ℕ} (h : 1 / 2 ^ n ≤ y) :
    -(n : ℝ) * Real.log 2 ≤ Real.log y := by
  have := Real.log_le_log (by positivity) h
  rw [one_div, Real.log_inv, Real.log_pow] at this
  linarith only [this]

/-- **`log |x|`** by `lnDD`, subnormals scaled. -/
theorem lgFastLnAbs_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx0 : val x ≠ 0)
    (hx : |val x| < 2 ^ (-56 : ℤ)) :
    Fin64 (lgFastLnAbs nf x).1 ∧ Fin64 (lgFastLnAbs nf x).2 ∧
      |val (lgFastLnAbs nf x).1 + val (lgFastLnAbs nf x).2 - Real.log (|val x|)| ≤ 1 / 2 ^ 76 ∧
      |val (lgFastLnAbs nf x).2| ≤ 1 / 2 ^ 39 ∧ |val (lgFastLnAbs nf x).1| ≤ 800 := by
  set a := ExecFloat.Binary.abs x with ha
  have fa : Fin64 a := abs_fin fx
  have va : val a = |val x| := val_abs fx
  have va0 : 0 < val a := by rw [va]; exact abs_pos.2 hx0
  obtain ⟨w0, wt⟩ := Mathri.F64.word_pos fa va0
  set w := ExecFloat.Binary.toNatBits a with hw
  have ea : a = fw w := (ExecFloat.Binary.ofNatBits_toNatBits a).symm
  have h56 : (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 := by norm_num
  have va1 : val a ≤ 1 := by
    rw [va]
    have : (1 : ℝ) / 2 ^ 56 ≤ 1 := by norm_num
    rw [h56] at hx
    linarith only [hx, this]
  have lg0 : Real.log (val a) ≤ 0 := Real.log_nonpos va0.le va1
  obtain ⟨l2a, l2b⟩ := log2_bd
  have e : lgFastLnAbs nf x = if w < 0x0010000000000000 then
      ddAdd (lnDD nf (a * fw 0x4350000000000000, fw 0))
        (ddNeg (lnDD nf (fw 0x4350000000000000, fw 0)))
    else lnDD nf (a, fw 0) := rfl
  rw [e, ← va]
  obtain ⟨f54, v54⟩ := two54
  obtain ⟨fz, vz⟩ := fw0
  -- the common conclusion
  have final : ∀ s : Binary64 × Binary64, Fin64 s.1 → Fin64 s.2 →
      |val s.1 + val s.2 - Real.log (val a)| ≤ 1 / 2 ^ 76 → |val s.2| ≤ 1 / 2 ^ 39 →
      -746 ≤ Real.log (val a) →
      Fin64 s.1 ∧ Fin64 s.2 ∧ |val s.1 + val s.2 - Real.log (val a)| ≤ 1 / 2 ^ 76 ∧
        |val s.2| ≤ 1 / 2 ^ 39 ∧ |val s.1| ≤ 800 := by
    intro s f1 f2 h1 h2 h3
    refine ⟨f1, f2, h1, h2, ?_⟩
    have b : |val s.1| ≤ |val s.1 + val s.2| + |val s.2| := by
      have := abs_sub (val s.1 + val s.2) (val s.2)
      rwa [add_sub_cancel_right] at this
    have c := abs_le_of_sub h1
    have d : |Real.log (val a)| ≤ 746 := by rw [abs_of_nonpos lg0]; linarith only [h3]
    have t : (1 : ℝ) / 2 ^ 76 + 1 / 2 ^ 39 ≤ 1 := by norm_num
    linarith only [b, c, d, h2, t]
  split_ifs with hw52
  · have hw52' : w < 2 ^ 52 := by simpa using hw52
    have vw : val a = (w : ℝ) * 2 ^ (-1074 : ℤ) := by
      rw [ea]; exact (val_sub_word hw52').2
    have w1 : (1 : ℝ) ≤ w := by exact_mod_cast w0
    have vy : val a * 2 ^ 54 = (w : ℝ) * 2 ^ (-1020 : ℤ) := by
      rw [vw, mul_assoc, show (2 : ℝ) ^ 54 = 2 ^ (54 : ℤ) by norm_num,
        ← zpow_add₀ two_ne_zero]
      norm_num
    have gy : OnGrid (val a * 2 ^ 54) := by
      rw [vy]
      have := onGrid_of_int_le (w : ℤ) (-1020) (by
        rw [abs_of_nonneg (by positivity)]
        have : (w : ℤ) < 2 ^ 52 := by exact_mod_cast hw52'
        omega) (by norm_num)
      simpa using this
    have fy : Fin64 (a * fw 0x4350000000000000) := mul_fin fa f54 (by
      rw [v54, abs_of_nonneg (by positivity)]
      have n : (1 : ℝ) * 2 ^ 54 ≤ 2 ^ (1023 : ℤ) := by norm_num
      exact (mul_le_mul_of_nonneg_right va1 (by positivity)).trans n)
    have vy' : val (a * fw 0x4350000000000000) = val a * 2 ^ 54 := by
      rw [mul_val fy, v54, roundAt_of_onGrid gy]
    set y := a * fw 0x4350000000000000 with hy
    have ylo : (2 : ℝ) ^ (-1020 : ℤ) ≤ val y := by
      rw [vy', vy]
      exact le_mul_of_one_le_left (two_zpow_pos _).le w1
    have y0 : 0 < val y := lt_of_lt_of_le (two_zpow_pos _) ylo
    have ylog : Real.log (val y) = Real.log (val a) + 54 * Real.log 2 := by
      rw [vy', Real.log_mul va0.ne' (by positivity), Real.log_pow]; norm_num
    have zlog : Real.log (val (fw 0x4350000000000000)) = 54 * Real.log 2 := by
      rw [v54, Real.log_pow]; norm_num
    have ylog0 : -708 ≤ Real.log (val y) := by
      have h : 1 / 2 ^ 1020 ≤ val y := by
        have e : (2 : ℝ) ^ (-1020 : ℤ) = 1 / 2 ^ 1020 := by
          rw [zpow_neg, one_div]; norm_num
        rwa [e] at ylo
      have := log_pow2_le h
      have m := mul_le_mul_of_nonneg_left l2b (show (0 : ℝ) ≤ 1020 by norm_num)
      push_cast at this
      linarith only [this, m]
    have ylog1 : Real.log (val y) ≤ 38 := by
      rw [ylog]
      linarith only [lg0, l2b]
    have p1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ylo
    obtain ⟨g1, g2, g3, g4⟩ := lnDD_spec nf (a := (y, fw 0)) fy fz p1022
      (by rw [vz, abs_zero]; positivity)
    have q54 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (fw 0x4350000000000000) := by
      rw [v54]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ 0 by norm_num))
        (by rw [zpow_zero]; exact one_le_pow₀ (by norm_num))
    obtain ⟨k1, k2, k3, k4⟩ := lnDD_spec nf (a := (fw 0x4350000000000000, fw 0)) f54 fz q54
      (by rw [vz, abs_zero, v54]; positivity)
    simp only [vz, add_zero] at g3 g4 k3 k4
    rw [zlog] at k3 k4
    have gl : |val (lnDD nf (y, fw 0)).2| ≤ 709 / 2 ^ 50 := by
      refine g4.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have : |Real.log (val y)| ≤ 708 := by
        rw [abs_le]; exact ⟨ylog0, ylog1.trans (by norm_num)⟩
      linarith only [this]
    have kl : |val (lnDD nf (fw 0x4350000000000000, fw 0)).2| ≤ 39 / 2 ^ 50 := by
      refine k4.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [abs_of_nonneg (by linarith only [l2a])]
      linarith only [l2b]
    have gh : |val (lnDD nf (y, fw 0)).1| ≤ 709 := by
      have b : |val (lnDD nf (y, fw 0)).1| ≤
          |val (lnDD nf (y, fw 0)).1 + val (lnDD nf (y, fw 0)).2| +
            |val (lnDD nf (y, fw 0)).2| := by
        have := abs_sub (val (lnDD nf (y, fw 0)).1 + val (lnDD nf (y, fw 0)).2)
          (val (lnDD nf (y, fw 0)).2)
        rwa [add_sub_cancel_right] at this
      have c := abs_le_of_sub g3
      have d : |Real.log (val y)| ≤ 708 := by
        rw [abs_le]; exact ⟨ylog0, ylog1.trans (by norm_num)⟩
      have t : (1 : ℝ) / 2 ^ 78 + 709 / 2 ^ 50 ≤ 1 / 2 := by norm_num
      linarith only [b, c, d, gl, t]
    have kh : |val (lnDD nf (fw 0x4350000000000000, fw 0)).1| ≤ 39 := by
      have b : |val (lnDD nf (fw 0x4350000000000000, fw 0)).1| ≤
          |val (lnDD nf (fw 0x4350000000000000, fw 0)).1 +
              val (lnDD nf (fw 0x4350000000000000, fw 0)).2| +
            |val (lnDD nf (fw 0x4350000000000000, fw 0)).2| := by
        have := abs_sub (val (lnDD nf (fw 0x4350000000000000, fw 0)).1 +
          val (lnDD nf (fw 0x4350000000000000, fw 0)).2)
          (val (lnDD nf (fw 0x4350000000000000, fw 0)).2)
        rwa [add_sub_cancel_right] at this
      have c := abs_le_of_sub k3
      have d : |54 * Real.log 2| ≤ 38 := by
        rw [abs_of_nonneg (by linarith only [l2a])]; linarith only [l2b]
      have t : (1 : ℝ) / 2 ^ 78 + 39 / 2 ^ 50 ≤ 1 / 2 := by norm_num
      linarith only [b, c, d, kl, t]
    set g := lnDD nf (y, fw 0) with hg
    set k := lnDD nf (fw 0x4350000000000000, fw 0) with hk
    have n1 : Fin64 (ddNeg k).1 := neg_fin k1
    have n2 : Fin64 (ddNeg k).2 := neg_fin k2
    have v1 : val (ddNeg k).1 = -val k.1 := val_neg k1
    have v2 : val (ddNeg k).2 = -val k.2 := val_neg k2
    have big : (800 : ℝ) ≤ 2 ^ 400 :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 10 ≤
          400))
    have small : ∀ q : ℝ, q ≤ 800 / 2 ^ 50 → q ≤ 2 ^ 400 := fun q h =>
      h.trans ((div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans big)
    obtain ⟨s1, s2, s3, s4, -⟩ := ddAdd_spec (a := g) (b := ddNeg k) (A := 709)
      (α := 709 / 2 ^ 50) (B := 39) (β := 39 / 2 ^ 50) g1 g2 n1 n2 gh gl
      (by rw [v1, abs_neg]; exact kh) (by rw [v2, abs_neg]; exact kl)
      (le_trans (by norm_num) big) (small _ (div_le_div_of_nonneg_right (by norm_num)
        (by positivity))) (le_trans (by norm_num) big)
      (small _ (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    refine final _ s1 s2 ?_ ?_ ?_
    · rw [v1, v2] at s3
      have t1 := abs_sub_le (val (ddAdd g (ddNeg k)).1 + val (ddAdd g (ddNeg k)).2)
        (val g.1 + val g.2 + (-val k.1 + -val k.2)) (Real.log (val a))
      have t2 : |val g.1 + val g.2 + (-val k.1 + -val k.2) - Real.log (val a)| ≤
          1 / 2 ^ 78 + 1 / 2 ^ 78 := by
        have e1 : val g.1 + val g.2 + (-val k.1 + -val k.2) - Real.log (val a) =
            (val g.1 + val g.2 - Real.log (val y)) - (val k.1 + val k.2 - 54 * Real.log 2) := by
          rw [ylog]; ring
        rw [e1]
        exact (abs_sub _ _).trans (add_le_add g3 k3)
      have c : (1 : ℝ) / 2 ^ 102 * (709 + 39) + 1 / 2 ^ 50 * (709 / 2 ^ 50 + 39 / 2 ^ 50) +
          1 / 2 ^ 280 + (1 / 2 ^ 78 + 1 / 2 ^ 78) ≤ 1 / 2 ^ 76 := by norm_num
      linarith only [t1, t2, s3, c]
    · have c : (1 : ℝ) / 2 ^ 51 * (709 + 39) + 1 / 2 ^ 50 * (709 / 2 ^ 50 + 39 / 2 ^ 50) +
          1 / 2 ^ 280 ≤ 1 / 2 ^ 39 := by norm_num
      exact s4.trans c
    · rw [ylog] at ylog0
      linarith only [ylog0, l2b]
  · have hw52' : 2 ^ 52 ≤ w := by
      have h : ¬ w < 2 ^ 52 := by simpa using hw52
      omega
    have vlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a := by
      have hE : w / 2 ^ 52 < 2047 := by omega
      have := (val_ofNatBits_normal false (w / 2 ^ 52) (w % 2 ^ 52) (by omega) hE
        (Nat.mod_lt _ (by norm_num))).2
      rw [show (if false = true then 2 ^ 63 else 0) + w / 2 ^ 52 * 2 ^ 52 + w % 2 ^ 52 = w by
        simp; omega] at this
      change val (fw w) = _ at this
      rw [← ea] at this
      rw [this]
      simp only [Bool.false_eq_true, ite_false, one_mul]
      have h1 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right _ _
      have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h3 := mul_le_mul h1 h2 (two_zpow_pos _).le (by positivity)
      have h4 : (2 : ℝ) ^ 52 * 2 ^ (-1074 : ℤ) = 2 ^ (-1022 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
      linarith only [h3, h4]
    have llo : -746 ≤ Real.log (val a) := by
      have h : 1 / 2 ^ 1022 ≤ val a := by
        have e : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by rw [zpow_neg, one_div]; norm_num
        rwa [e] at vlo
      have := log_pow2_le h
      have m := mul_le_mul_of_nonneg_left l2b (show (0 : ℝ) ≤ 1022 by norm_num)
      push_cast at this
      linarith only [this, m]
    obtain ⟨g1, g2, g3, g4⟩ := lnDD_spec nf (a := (a, fw 0)) fa fz vlo
      (by rw [vz, abs_zero]; positivity)
    simp only [vz, add_zero] at g3 g4
    refine final _ g1 g2 (g3.trans ?_) (g4.trans ?_) llo
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · have : |Real.log (val a)| ≤ 746 := by rw [abs_of_nonpos lg0]; linarith only [llo]
      have m := div_le_div_of_nonneg_right (show 1 + |Real.log (val a)| ≤ 747 by
        linarith only [this]) (show (0 : ℝ) ≤ 2 ^ 50 by positivity)
      have n : (747 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 39 := by norm_num
      exact m.trans n

/-- `log Γ(1 + x) = -γx` within `2^-74` for `|x| < 2^-56`, `γ` the constant `fcw 9`. -/
private theorem lg_one {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 56) :
    |Real.log (Real.Gamma (1 + x)) + val (fcw 9) * x| ≤ 1 / 2 ^ 74 := by
  obtain ⟨oc, z0, z1, hg, hr, f9, -⟩ := lg16_ok
  set ws := lgC.getD 16 [] with hws
  have hz : |32 * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    have : (32 : ℝ) * (1 / 2 ^ 56) ≤ 1 / 2 := by norm_num
    linarith only [hx, this]
  have c := lgC_spec (k := 16) (by norm_num) hz
  have harg : 1 + (((16 : ℕ) : ℝ) - 16 + 32 * x) / 32 = 1 + x := by push_cast; ring
  rw [harg, ← hws, cellPv_eq_cellEx] at c
  have hc := oc
  simp only [coefOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4),
    List.mem_range] at hc
  obtain ⟨⟨⟨-, hfin⟩, hco⟩, -⟩ := hc
  have w := fun i => val_word_dq hfin i
  have v9 : val (fcw 9) = (dq (fc.getD 9 0) : ℝ) := (of_decodes (decodes_dq f9)).2
  have hdrop : (ws.drop 8).all isFinW = true :=
    List.all_eq_true.2 fun a hm => List.all_eq_true.1 hfin a (List.mem_of_mem_drop hm)
  have hrv := rv_le (z := 32 * x) (Z := ((1 / 2 : ℚ) : ℝ)) (by push_cast; exact hz)
    (words_le _ hdrop)
  have hS : hornSum ((1 / 2 : ℚ) : ℝ)
      (((ws.drop 8).map fun a => |dq a|).map fun a : ℚ => (a : ℝ)) =
      (qS (1 / 2) (qB ws) : ℝ) := cast_qS _ _
  rw [hS] at hrv
  unfold cellEx at c
  rw [(w 0).2, (w 1).2, (w 2).2, (w 3).2, (w 4).2, (w 5).2, (w 6).2, (w 7).2, z0, z1] at c
  set r := rv (32 * x) ((ws.drop 8).map fun a => val (fw a))
  set c1 : ℝ := (dq (ws.getD 2 0) : ℝ) + (dq (ws.getD 3 0) : ℝ) with hc1
  set c2 : ℝ := (dq (ws.getD 4 0) : ℝ) + (dq (ws.getD 5 0) : ℝ) with hc2
  set c3 : ℝ := (dq (ws.getD 6 0) : ℝ) + (dq (ws.getD 7 0) : ℝ) with hc3
  have cb : ∀ j, j < 4 → |(dq (ws.getD (2 * j) 0) : ℝ) + (dq (ws.getD (2 * j + 1) 0) : ℝ)| ≤
      2 * (qH ws j : ℝ) := by
    intro j hj
    have h1 := (Rat.cast_le (K := ℝ)).2 (hco j hj).1
    push_cast at h1
    have e : |(dq (ws.getD (2 * j) 0) : ℝ)| = (qH ws j : ℝ) := by
      rw [qH, Rat.cast_abs]
    have h2 : (qH ws j : ℝ) / 2 ^ 52 ≤ qH ws j :=
      div_le_self (e ▸ abs_nonneg _) (one_le_pow₀ (by norm_num))
    have := abs_add_le (dq (ws.getD (2 * j) 0) : ℝ) (dq (ws.getD (2 * j + 1) 0) : ℝ)
    linarith only [this, e, h1, h2]
  have b2 := cb 2 (by norm_num)
  have b3 := cb 3 (by norm_num)
  norm_num only at b2 b3
  rw [← hc2] at b2
  rw [← hc3] at b3
  have hr' := (Rat.cast_le (K := ℝ)).2 hr
  push_cast at hr'
  have hg' := (Rat.cast_le (K := ℝ)).2 hg
  push_cast at hg'
  rw [← v9] at hg'
  have hg'' : |32 * c1 + val (fcw 9)| ≤ 1 / 2 ^ 50 := hg'
  have q2 : (0 : ℝ) ≤ qH ws 2 := by unfold qH; push_cast; exact abs_nonneg _
  have q3 : (0 : ℝ) ≤ qH ws 3 := by unfold qH; push_cast; exact abs_nonneg _
  have S0 : (0 : ℝ) ≤ qS (1 / 2) (qB ws) := by
    have := (abs_nonneg _).trans hrv
    exact this
  have hrv' : |r| ≤ (qS (1 / 2) (qB ws) : ℝ) := hrv
  have hz' : |32 * x| ≤ 1 := hz.trans (by norm_num)
  have rest : |c2 + 32 * x * (c3 + 32 * x * r)| ≤ 1 := by
    have s1 : |32 * x * r| ≤ (qS (1 / 2) (qB ws) : ℝ) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hz').trans hrv'
    have s2 : |c3 + 32 * x * r| ≤ 2 * (qH ws 3 : ℝ) + qS (1 / 2) (qB ws) :=
      (abs_add_le _ _).trans (add_le_add b3 s1)
    have s3 : |32 * x * (c3 + 32 * x * r)| ≤ 2 * (qH ws 3 : ℝ) + qS (1 / 2) (qB ws) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hz').trans s2
    have s4 := (abs_add_le c2 (32 * x * (c3 + 32 * x * r))).trans (add_le_add b2 s3)
    linarith only [s4, hr']
  set R := c2 + 32 * x * (c3 + 32 * x * r) with hR
  have c' : |32 * x * (c1 + 32 * x * R) - Real.log (Real.Gamma (1 + x))| ≤ 1 / 2 ^ 75 := by
    have e : ((0 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) + 32 * x * (c1 + 32 * x * R) =
        32 * x * (c1 + 32 * x * R) := by push_cast; ring
    rw [e] at c
    exact c
  have t1 : |x * (32 * c1 + val (fcw 9))| ≤ 1 / 2 ^ 56 * (1 / 2 ^ 50) := by
    rw [abs_mul]; exact mul_le_mul hx hg'' (abs_nonneg _) (by positivity)
  have t2 : |1024 * x ^ 2 * R| ≤ 1024 * (1 / 2 ^ 56) ^ 2 * 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1024), abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2)
      (by norm_num)) rest (abs_nonneg _) (by positivity)
  have e2 : Real.log (Real.Gamma (1 + x)) + val (fcw 9) * x =
      x * (32 * c1 + val (fcw 9)) + 1024 * x ^ 2 * R -
        (32 * x * (c1 + 32 * x * R) - Real.log (Real.Gamma (1 + x))) := by ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  have t3 := abs_add_le (x * (32 * c1 + val (fcw 9))) (1024 * x ^ 2 * R)
  have n : (1 : ℝ) / 2 ^ 56 * (1 / 2 ^ 50) + 1024 * (1 / 2 ^ 56) ^ 2 * 1 + 1 / 2 ^ 75 ≤
      1 / 2 ^ 74 := by norm_num
  linarith only [t1, t2, t3, c', n]

/-- **The tiny path** (measured `2^-84.4`). -/
theorem lgFastTiny_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx0 : val x ≠ 0)
    (hx : |val x| < 2 ^ (-56 : ℤ)) :
    Fin64 (lgFastTiny nf x).1 ∧ Fin64 (lgFastTiny nf x).2 ∧
      |val (lgFastTiny nf x).1 + val (lgFastTiny nf x).2 - lgam (val x)| ≤
        |lgam (val x)| / 2 ^ 66 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := lgFastLnAbs_spec nf fx hx0 hx
  have h56 : (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 := by norm_num
  have hx' : |val x| ≤ 1 / 2 ^ 56 := by rw [← h56]; exact hx.le
  obtain ⟨-, -, -, -, -, f9, b9⟩ := lg16_ok
  have c9 : Fin64 (fcw 9) := (of_decodes (decodes_dq f9)).1
  have v9 : val (fcw 9) = (dq (fc.getD 9 0) : ℝ) := (of_decodes (decodes_dq f9)).2
  have b9' : |val (fcw 9)| ≤ 1 := by
    rw [v9]; have := (Rat.cast_le (K := ℝ)).2 b9; push_cast at this; exact this
  have gx : |val (fcw 9) * val x| ≤ 1 / 2 ^ 56 := by
    rw [abs_mul]
    have := mul_le_mul b9' hx' (abs_nonneg _) zero_le_one
    rwa [one_mul] at this
  have ft : Fin64 (fcw 9 * x) := mul_fin c9 fx (by
    refine gx.trans ?_
    have n : (1 : ℝ) / 2 ^ 56 ≤ 2 ^ (1023 : ℤ) := by norm_num
    exact n)
  have et : |val (fcw 9 * x) - val (fcw 9) * val x| ≤ 1 / 2 ^ 108 := by
    rw [mul_val ft]
    refine (Mathri.F64.rerr _).trans ?_
    have m := mul_le_mul_of_nonneg_left gx (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 56) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 108 := by norm_num
    linarith only [m, n]
  have tb : |val (fcw 9 * x)| ≤ 1 / 2 ^ 55 := by
    have a := abs_le_of_sub et
    have n : (1 : ℝ) / 2 ^ 56 + 1 / 2 ^ 108 ≤ 1 / 2 ^ 55 := by norm_num
    linarith only [a, gx, n]
  set l := lgFastLnAbs nf x with hl
  have n1 : Fin64 (ddNeg l).1 := neg_fin g1
  have n2 : Fin64 (ddNeg l).2 := neg_fin g2
  have v1 : val (ddNeg l).1 = -val l.1 := val_neg g1
  have v2 : val (ddNeg l).2 = -val l.2 := val_neg g2
  have nt : Fin64 (-(fcw 9 * x)) := neg_fin ft
  have vt : val (-(fcw 9 * x)) = -val (fcw 9 * x) := val_neg ft
  have big : (800 : ℝ) ≤ 2 ^ 400 :=
    le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 10 ≤ 400))
  have small : ∀ k : ℕ, (1 : ℝ) / 2 ^ k ≤ 2 ^ 400 := fun k =>
    (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans (one_le_pow₀ (by norm_num))
  obtain ⟨s1, s2, s3, -, -⟩ := ddAddD_spec (a := ddNeg l) (b := -(fcw 9 * x)) (A := 800)
    (α := 1 / 2 ^ 39) (B := 1 / 2 ^ 55) n1 n2 nt (by rw [v1, abs_neg]; exact g5)
    (by rw [v2, abs_neg]; exact g4) (by rw [vt, abs_neg]; exact tb) big (small _) (small _)
  have er : lgFastTiny nf x = ddAddD (ddNeg l) (-(fcw 9 * x)) := rfl
  rw [er]
  refine ⟨s1, s2, ?_⟩
  set S := val (ddAddD (ddNeg l) (-(fcw 9 * x))).1 + val (ddAddD (ddNeg l) (-(fcw 9 * x))).2
    with hS
  -- `L = log Γ(1 + x) - log |x|`
  have h1x : 0 < 1 + val x := by
    have := (abs_le.1 hx').1
    have n : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 := by norm_num
    linarith only [this, n]
  have hG : 0 < Real.Gamma (1 + val x) := Real.Gamma_pos_of_pos h1x
  have eL : lgam (val x) = Real.log (Real.Gamma (1 + val x)) - Real.log (|val x|) := by
    have e : Real.Gamma (1 + val x) = val x * Real.Gamma (val x) := by
      rw [add_comm]; exact Real.Gamma_add_one hx0
    have hGx : Real.Gamma (val x) ≠ 0 := by
      intro h; rw [h, mul_zero] at e; exact hG.ne' e
    have e2 : Real.log (Real.Gamma (1 + val x)) =
        Real.log (|val x|) + Real.log (|Real.Gamma (val x)|) := by
      rw [← abs_of_pos hG, e, abs_mul, Real.log_mul (abs_ne_zero.2 hx0) (abs_ne_zero.2 hGx)]
    unfold lgam; linarith only [e2]
  have lg := lg_one hx'
  have llo : Real.log (|val x|) ≤ -38 := by
    have := Real.log_le_log (abs_pos.2 hx0) hx'
    rw [one_div, Real.log_inv, Real.log_pow] at this
    have l2 := Real.log_two_gt_d9
    push_cast at this
    linarith only [this, l2]
  have Llo : 37 ≤ |lgam (val x)| := by
    refine le_trans ?_ (le_abs_self _)
    have a := abs_le.1 lg
    have b := abs_le.1 gx
    have n : (1 : ℝ) / 2 ^ 74 + 1 / 2 ^ 56 ≤ 1 := by norm_num
    linarith only [eL, llo, a.1, b.2, n]
  have t1 := abs_sub_le S (val (ddNeg l).1 + val (ddNeg l).2 + val (-(fcw 9 * x))) (lgam (val x))
  have t2 : |val (ddNeg l).1 + val (ddNeg l).2 + val (-(fcw 9 * x)) - lgam (val x)| ≤
      1 / 2 ^ 76 + 1 / 2 ^ 108 + 1 / 2 ^ 74 := by
    have e1 : val (ddNeg l).1 + val (ddNeg l).2 + val (-(fcw 9 * x)) - lgam (val x) =
        -(val l.1 + val l.2 - Real.log (|val x|)) - (val (fcw 9 * x) - val (fcw 9) * val x) -
          (Real.log (Real.Gamma (1 + val x)) + val (fcw 9) * val x) := by
      rw [v1, v2, vt, eL]; ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ lg)
    refine (abs_sub _ _).trans (add_le_add ?_ et)
    rw [abs_neg]; exact g3
  have c : (1 : ℝ) / 2 ^ 102 * (800 + 1 / 2 ^ 55) + 1 / 2 ^ 50 * (1 / 2 ^ 39) + 1 / 2 ^ 280 +
      (1 / 2 ^ 76 + 1 / 2 ^ 108 + 1 / 2 ^ 74) ≤ 37 / 2 ^ 66 := by norm_num
  have m := div_le_div_of_nonneg_right Llo (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
  linarith only [t1, t2, s3, c, m]

end Mathri.Lgamma
