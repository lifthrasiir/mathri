/-
The rounding test of the first stage of the correctly rounded binary64 `tanh`: `y = RN(V)` is kept
when `RN(|y| - s) = |y|` for `s = RN(|d| + E)`, `d = V - y`. The gap below `|y|` is at most the gap
above, so everything closer than `s` to `y` rounds to `y`, on both sides (`rn_gap`, `rn_gap_abs`).
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickFn
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickTest
import Mathri.Exp2.F64.Err
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Everything closer than `s` to a positive binary64 `y` rounds to `y`, if `y - s` does. -/
theorem rn_gap {y s Y : ℝ} (hy : OnGrid y) (hy1 : (2 : ℝ) ^ (-500 : ℤ) ≤ y)
    (h : Model.roundAt fmt (y - s) = y) (hY : |Y - y| < s) : Model.roundAt fmt Y = y := by
  have hy0 : 0 < y := (two_zpow_pos _).trans_le hy1
  have hs0 : 0 < s := (abs_nonneg _).trans_lt hY
  obtain ⟨Y1, Y2⟩ := abs_lt.1 hY
  obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow (y := (2 : ℝ)) hy0 (by norm_num)
  have hE : -501 ≤ E := by
    have : (2 : ℝ) ^ (-500 : ℤ) < 2 ^ (E + 1) := hy1.trans_lt hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  set U : ℝ := 2 ^ (E - 52) with hU
  have hU0 : 0 < U := two_zpow_pos _
  have hUE : (2 : ℝ) ^ E = 2 ^ 52 * U := by
    rw [hU, zpow_sub₀ (by norm_num)]; norm_num; field_simp
  rw [zpow_add₀ (by norm_num), zpow_one, hUE] at hE2
  obtain ⟨m, hm⟩ := exists_int_of_le hy E (by rw [abs_of_pos hy0]; exact hE1)
  rw [← hU] at hm
  -- `s ≤ U/2`, as `y - U` is a binary64
  have hm2 : (m : ℝ) < 2 ^ 53 := by
    have : (m : ℝ) * U < 2 ^ 53 * U := by rw [← hm]; linarith only [hE2]
    exact lt_of_mul_lt_mul_right this hU0.le
  have hm1 : (2 : ℝ) ^ 52 ≤ m := by
    have : (2 : ℝ) ^ 52 * U ≤ m * U := by rw [← hm, ← hUE]; exact hE1
    exact le_of_mul_le_mul_right this hU0
  have hm2' : m < 2 ^ 53 := by exact_mod_cast hm2
  have hm1' : 2 ^ 52 ≤ m := by exact_mod_cast hm1
  have hg : OnGrid (y - U) := by
    have : y - U = ((m - 1 : ℤ) : ℝ) * 2 ^ (E - 52) := by rw [hm, ← hU]; push_cast; ring
    rw [this]
    exact onGrid_of_int _ _ (by rw [abs_lt]; omega) (by omega)
  have hsU : s ≤ U / 2 := by
    have := round_nearest hg (y - s)
    rw [h, show y - (y - s) = s by ring, show y - U - (y - s) = s - U by ring, abs_of_pos hs0] at this
    rcases abs_cases (s - U) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at this <;> linarith only [this, hU0]
  -- between `y - s` and `y + U/2`
  have hw := onGrid_roundAt Y
  have hlo : y ≤ Model.roundAt fmt Y := by
    rw [← h]; exact Model.roundAt_mono fmt (by linarith only [Y1])
  have hn := round_nearest hy Y
  set w := Model.roundAt fmt Y
  rw [abs_sub_comm y Y] at hn
  have hwU : w < y + U := by
    have := (abs_le.1 hn).2
    linarith only [this, hY, hsU, Y2]
  obtain ⟨n, hnw⟩ := exists_int_of_le hw E (by rw [abs_of_nonneg (hy0.le.trans hlo)]; exact hE1.trans hlo)
  rw [← hU] at hnw
  have a1 : (n : ℝ) < m + 1 := by
    have : (n : ℝ) * U < (m + 1) * U := by rw [← hnw]; linarith only [hwU, hm]
    exact lt_of_mul_lt_mul_right this hU0.le
  have a2 : n < m + 1 := by exact_mod_cast a1
  have a3 : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
  have := mul_le_mul_of_nonneg_right a3 hU0.le
  exact le_antisymm (by linarith only [this, hnw, hm]) hlo

/-- `rn_gap` for either sign. -/
theorem rn_gap_abs {y s Y : ℝ} (hy : OnGrid y) (hy1 : (2 : ℝ) ^ (-500 : ℤ) ≤ |y|)
    (h : Model.roundAt fmt (|y| - s) = |y|) (hY : |Y - y| < s) : Model.roundAt fmt Y = y := by
  rcases le_or_gt 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy1 h; exact rn_gap hy hy1 h hY
  · rw [abs_of_neg h0] at hy1 h
    have := rn_gap (Y := -Y) (onGrid_neg hy) hy1 h (by
      rw [show -Y - -y = -(Y - y) by ring, abs_neg]; exact hY)
    rw [Model.roundAt_neg_nearest] at this
    linarith only [this]

/-! ## The residual -/

/-- `a - RN(a + b)` is a binary64 for `|b| ≤ |a|`. -/
private theorem sub_sum_onGrid {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (h1 : 1 / 20 ≤ |a|)
    (hab : |b| ≤ |a|) : OnGrid (a - Model.roundAt fmt (a + b)) := by
  have ha0 : 0 < |a| := by linarith only [h1]
  rcases lt_or_ge |b| (|a| / 2 ^ 54) with h | h
  · have e : Model.roundAt fmt (a + b) = a := by
      rcases le_or_gt 0 a with h0 | h0
      · rw [abs_of_nonneg h0] at h ha0
        exact rn_near ha ha0 (by rw [add_sub_cancel_left]; exact h)
      · rw [abs_of_neg h0] at h ha0
        have := rn_near (Y := -(a + b)) (onGrid_neg ha) ha0 (by
          rw [show -(a + b) - -a = -b by ring, abs_neg]; exact h)
        rw [Model.roundAt_neg_nearest] at this
        linarith only [this]
    rw [e, sub_self]; exact onGrid_zero
  · obtain ⟨K, hK1, hK2⟩ := exists_binade (abs_pos.1 ha0)
    have hb0 : 0 < |b| := lt_of_lt_of_le (by positivity) h
    obtain ⟨E, hE1, hE2⟩ := exists_binade (abs_pos.1 hb0)
    have hE : -1022 ≤ E := by
      have t : (2 : ℝ) ^ (-60 : ℤ) < 2 ^ (E + 1) := by
        refine lt_of_le_of_lt ?_ hE2
        refine le_trans ?_ h
        norm_num at h1 ⊢; linarith only [h1]
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 t
      omega
    have hEK : E ≤ K := by
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ((hE1.trans hab).trans_lt hK2)
      omega
    have := sub_round_onGrid2 (a := a) (b := -b) (K - 52) E (exists_int_of_le ha K hK1)
      (onGrid_neg hb) (by rw [abs_neg]; exact hE1) (by rw [abs_neg]; exact hE2) (by omega) (by
        rw [sub_neg_eq_add, show K - 52 + 54 = K + 1 + 1 by ring, zpow_add_one₀ (by norm_num) (K + 1)]
        have := abs_add_le a b
        linarith only [this, hab, hK2]) hE
    rwa [sub_neg_eq_add] at this

/-- `tqAbs` is the absolute value. -/
theorem tqAbs_spec {x : Binary64} (hx : Fin64 x) : Fin64 (tqAbs x) ∧ val (tqAbs x) = |val x| := by
  have e : tqAbs x = ExecFloat.Binary.abs x := by unfold tqAbs; rw [sp64_absW, abs_eq_word]
  rw [e]; exact ⟨abs_fin hx, val_abs hx⟩

private theorem tqWE_spec : Fin64 (d64 tqWE) ∧ val (d64 tqWE) = 3 / 2 ^ 54 ∧ Fin64 (d64 tqWF) ∧
    val (d64 tqWF) = 1 / 2 ^ 100 := by
  have h2 := of_decodes (w := tqWE) (q := 3 / 2 ^ 54) (by decide +kernel)
  have h3 := of_decodes (w := tqWF) (q := 1 / 2 ^ 100) (by decide +kernel)
  push_cast at h2 h3
  exact ⟨h2.1, h2.2, h3.1, h3.2⟩

/-- **The end of a first stage**: `RN(Y)`, for `Ts + l` closer than `E` to `Y`. -/
theorem tqEndE_spec {E Ts l z : Binary64} {Y : ℝ} (fT : Fin64 Ts) (fl : Fin64 l) (fE : Fin64 E)
    (hT1 : 1 / 20 ≤ |val Ts|) (hT2 : |val Ts| ≤ 1) (hl : |val l| ≤ 35 / 1000)
    (hE : |val E| ≤ 1 / 2 ^ 56) (hV : |val Ts + val l - Y| + 1 / 2 ^ 102 ≤ val E)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (tqEndE E Ts l z) ∧ val (tqEndE E Ts l z) = Model.roundAt fmt Y := by
  -- the sum
  obtain ⟨fy, -, ay⟩ := rn_add fT fl hT2 hl (by norm_num)
  have vy := add_val fy
  have hs := rnd_binade (val Ts + val l) 0 (by norm_num)
    ((abs_add_le _ _).trans (by norm_num; linarith only [hT2, hl]))
  have gd1 := sub_sum_onGrid (onGrid_val fT) (onGrid_val fl) hT1 (by linarith only [hT1, hl])
  have gd2 := add_err_onGrid (onGrid_val fT) (onGrid_val fl)
  rw [← vy] at hs gd1 gd2
  obtain ⟨fd1, -, ad1⟩ := rn_sub fT fy hT2 ay (by norm_num)
  have vd1 := sub_exact fd1 gd1
  obtain ⟨fd, -, -⟩ := rn_add fd1 fl ad1 hl (by norm_num)
  have ed : val (Ts - (Ts + l)) + val l = val Ts + val l - val (Ts + l) := by rw [vd1]; ring
  have vd := add_exact fd (by rw [ed]; exact gd2)
  rw [ed] at vd
  -- the half width
  obtain ⟨fay, val_ay⟩ := tqAbs_spec fy
  obtain ⟨fad, val_ad⟩ := tqAbs_spec fd
  unfold tqEndE
  dsimp only
  set y := Ts + l
  set d := (Ts - y) + l
  have hd : |val d| ≤ 1 / 2 ^ 52 := by
    rw [vd, abs_sub_comm]; refine hs.trans ?_; norm_num [η]
  have had : |val (tqAbs d)| ≤ 1 / 2 ^ 52 := by rw [val_ad, abs_abs]; exact hd
  obtain ⟨fs, -, as⟩ := rn_add fad fE had hE (by norm_num)
  have es := rnd_lt 51 (by norm_num) (show |val (tqAbs d) + val E| ≤ 1 / 2 ^ 51 from
    (abs_add_le _ _).trans ((add_le_add had hE).trans (by norm_num)))
  rw [← add_val fs, val_ad] at es
  set s := tqAbs d + E
  have hayb : |val (tqAbs y)| ≤ 2 * (1 + 35 / 1000) + 1 := by rw [val_ay, abs_abs]; exact ay
  obtain ⟨ft, -, -⟩ := rn_sub fay fs hayb as (by norm_num)
  have vt := sub_val ft
  split_ifs with h
  · obtain ⟨-, ht⟩ := val_of_word_eq fay h
    rw [vt, val_ay] at ht
    refine ⟨fy, (rn_gap_abs (onGrid_val fy) ?_ ht ?_).symm⟩
    · have h1 := abs_sub_abs_le_abs_sub (val Ts) (val y)
      have h2 : |val Ts - val y| ≤ |val Ts + val l - val y| + |val l| := by
        rw [show val Ts - val y = (val Ts + val l - val y) - val l by ring]; exact abs_sub _ _
      rw [← vd] at h2
      have h3 : (2 : ℝ) ^ (-500 : ℤ) ≤ 2 ^ (-7 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      refine h3.trans ?_
      norm_num at hd ⊢; linarith only [h1, h2, hd, hl, hT1]
    · have h1 := abs_add_le (Y - (val Ts + val l)) (val Ts + val l - val y)
      rw [show Y - (val Ts + val l) + (val Ts + val l - val y) = Y - val y by ring, ← vd,
        abs_sub_comm Y (val Ts + val l)] at h1
      have h3 := (abs_le.1 es).1
      norm_num at hV h1 h3 ⊢; linarith only [hV, h1, h3]
  · exact hz

/-- **The end of the first stage** with FMA, for `Ts + l` within the error of `tq_err` of `Y`. -/
theorem tqEnd_spec {Ts l z : Binary64} {Y : ℝ} (fT : Fin64 Ts) (fl : Fin64 l)
    (hT1 : 1 / 20 ≤ |val Ts|) (hT2 : |val Ts| ≤ 1) (hl : |val l| ≤ 34 / 1000)
    (hV : |val Ts + val l - Y| ≤ 1 / 9007199254740992 * (145 / 100) * |val l| + 1 / 2 ^ 101)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (tqEndF Ts l z) ∧ val (tqEndF Ts l z) = Model.roundAt fmt Y := by
  obtain ⟨fE, vE, fF, vF⟩ := tqWE_spec
  obtain ⟨fal, val_al⟩ := tqAbs_spec fl
  have hal : |val (tqAbs l)| ≤ 34 / 1000 := by rw [val_al, abs_abs]; exact hl
  have hTE : |val (d64 tqWE)| ≤ 3 / 2 ^ 54 := by rw [vE, abs_of_pos (by positivity)]
  have hTF : |val (d64 tqWF)| ≤ 1 / 2 ^ 100 := by rw [vF, abs_of_pos (by positivity)]
  obtain ⟨fEE, -, -⟩ := rn_fma fal fE fF hal hTE hTF (by norm_num)
  have eE := rnd_lt 57 (by norm_num) (show |val (tqAbs l) * val (d64 tqWE) + val (d64 tqWF)| ≤ 1 / 2 ^ 57 from
    (abs_add_le _ _).trans ((add_le_add (pm hal hTE) hTF).trans (by norm_num)))
  rw [← fma_val fEE, vE, vF, val_al] at eE
  refine tqEndE_spec fT fl fEE hT1 hT2 (hl.trans (by norm_num)) ?_ ?_ hz
  · have h1 := abs_le_of_sub eE
    rw [abs_of_nonneg (by positivity : 0 ≤ |val l| * (3 / 2 ^ 54) + 1 / 2 ^ 100)] at h1
    norm_num at h1 ⊢; linarith only [h1, hl]
  · have h2 := (abs_le.1 eE).1
    have h4 := abs_nonneg (val l)
    norm_num at hV h2 ⊢; linarith only [hV, h2, h4]

end Mathri.Sinh
