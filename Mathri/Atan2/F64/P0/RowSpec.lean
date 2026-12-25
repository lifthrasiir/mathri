/-
The kernel of the binary64 `mathri_atan2_p0` (`Mathri.Atan2.F64.P0.RowFn`) in floating point, on the
arguments `RowArg` of a row: `fh` and what it misses of the constant angle (`kc_front`), the sum of a
kernel, within `0.49·2^-53·|F|` of `F` before the last rounding and so faithful (`kc_end`, for `atan2pi`
too), and that of `atan2` (`kcF_close`).
-/
module

public import Mathri.Atan2.F64.P0.RowRed
import Mathri.Atan2.F64.P0.RowReal
import Mathri.Atan2.F64.CR.ZKerF
import Mathri.Atan2.F64.CR.ZFront
import Mathri.Atan2.F64.CR.ZOps
import Mathri.Atan2.F32.CR.Row.Quot
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 Mathri.Atan2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- What the kernels need of `q`: `h³·q(h²)` near `arctan h - h`. -/
def KcPoly (W : KcW) (fm : Bool) : Prop :=
  ∀ h : Binary64, Fin64 h → |val h| ≤ 0.0387 + 1 / 2 ^ 40 → Fin64 (kcQ W fm (h * h)) ∧
    |val (kcQ W fm (h * h))| ≤ 2 ∧
    |val h * (val h * val h) * val (kcQ W fm (h * h)) - (Real.arctan (val h) - val h)| ≤ |val h| / 2 ^ 57

/-- `κ·|H|` against the result. -/
theorem RowArg.HF {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g) :
    κ * |H| ≤ 1.001 * |F| := by
  rcases A.cases with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
  · exact h
  · linarith only [h, abs_nonneg F]

/-- **The constant angle** `C₀ + g·κ·A₀`: `fh` and what it misses. -/
theorem kc_front {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    (hF : 1 / 2 ^ 61 ≤ |F|) (fm : Bool) :
    Fin64 (ma fm g t C) ∧ Fin64 (kcL fm t C g) ∧
      val (ma fm g t C) + val (kcL fm t C g) = val C + val g * val t ∧
      |val (kcL fm t C g)| ≤ |F| / 2 ^ 48 ∧ |val (ma fm g t C)| ≤ 7 ∧
      |val (ma fm g t C)| ≤ 5 * |F| ∧ |C₀| + 2 * val t ≤ 4.02 * |F| ∧
      (val (ma fm g t C) = 0 ∨ (1 / 2 ^ 100 ≤ |val (ma fm g t C)| ∧
        κ * |H| ≤ 0.99 * |val (ma fm g t C)|)) := by
  have g1 := A.g1
  have hF0 : 0 < |F| := lt_of_lt_of_le (by positivity) hF
  have hκ0 : 0 < κ := by linarith only [A.κ0]
  have hgr : val g = 1 ∨ val g = -1 := by
    rcases abs_cases (val g) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at g1
    · exact .inl g1
    · exact .inr (by linarith only [g1])
  have gt : |val g * val t| = val t := by rw [abs_mul, g1, one_mul, abs_of_nonneg A.t0]
  have big : ∀ {v : ℝ}, |v| ≤ 32 → |v| ≤ 2 ^ 1000 := fun h =>
    h.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 5 ≤ 1000)))
  have t1 := A.t1
  have hC4 := A.C4
  have hp := w_mul_exact A.fg A.ft (big (by rw [gt]; linarith only [t1])) (by
    rcases hgr with h | h <;> rw [h]
    · rw [one_mul]; exact onGrid_val A.ft
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val A.ft))
  -- the sizes
  have hS : |C₀| + 2 * val t ≤ 4.02 * |F| := by
    rcases A.cases with ⟨-, h1, h2, -⟩ | ⟨-, h⟩
    · rw [h1, h2, abs_zero]; linarith only [hF0]
    · linarith only [h]
  have hC0 := abs_nonneg C₀
  have hCC : |val C| ≤ |C₀| * (1 + 1 / 2 ^ 53) := by
    have := abs_le_of_sub A.eC; linarith only [this]
  have hsum := abs_add_le (val C) (val g * val t)
  rw [gt] at hsum
  have hsF : |val C + val g * val t| ≤ 4.03 * |F| := by linarith only [hsum, hCC, hS, A.t0, hF0]
  -- the order of `C` and `g·t`
  have hA4 : A₀ ≤ Real.pi / 4 := by
    rw [A.eA, ← Real.arctan_one]; exact Real.arctan_strictMono.monotone A.c1
  have hord : val C = 0 ∨ (1 / 2 ^ 100 ≤ |val C| ∧ |val (g * t)| ≤ |val C|) := by
    rcases A.C_ge with h | h
    · left
      have := A.eC
      rw [h, abs_zero, mul_zero, sub_zero] at this
      exact abs_nonpos_iff.1 this
    · right
      have k1 := abs_sub_abs_le_abs_sub C₀ (val C)
      rw [abs_sub_comm] at k1
      have k2 := A.eC
      have k3 := mul_le_mul_of_nonneg_left hA4 hκ0.le
      have k4 := (abs_le.1 A.et).2
      have k5 := mul_le_mul A.κ0 (show (1 : ℝ) ≤ Real.pi / 2 by linarith only [Real.pi_gt_three])
        (by norm_num) hκ0.le
      rw [hp.2, gt]
      constructor <;> linarith only [k1, k2, k3, k4, k5, h, A.t0]
  obtain ⟨fs, fe, hse, he, -⟩ := z2_f2s A.fC hp.1 (by linarith only [hC4]) (by
    rw [hp.2, gt]; linarith only [t1]) hord
  rw [hp.2] at hse he
  -- the programs' operations have those values
  obtain ⟨ff, vf⟩ := ma_exact fm A.fg A.ft A.fC hp (big (by
    rw [add_comm]; linarith only [hsum, hC4, t1]))
  have ef : val (ma fm g t C) = val (C + g * t) := by rw [vf, add_val fs, hp.2, add_comm]
  have hf7 : |val (ma fm g t C)| ≤ 7 := by
    have k1 := abs_sub (val C + val g * val t) (val (C - (C + g * t) + g * t))
    rw [← hse, add_sub_cancel_right, hse] at k1
    have t2 : (5 : ℝ) / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 := by norm_num
    rw [ef]; linarith only [k1, he, hsum, hC4, t1, t2]
  have hd : |val C - val (ma fm g t C)| ≤ 32 := by
    have := abs_sub (val C) (val (ma fm g t C)); linarith only [this, hC4, hf7]
  obtain ⟨fd, -⟩ := w_sub A.fC ff (big hd)
  obtain ⟨fd', -⟩ := w_sub A.fC fs (by rw [← ef]; exact big hd)
  have ed : val (C - ma fm g t C) = val (C - (C + g * t)) := by rw [sub_val fd, sub_val fd', ef]
  have hd2 : |val (C - ma fm g t C)| ≤ 16 := by
    have k1 := rnd200' (val C - val (ma fm g t C))
    rw [← sub_val fd] at k1
    have k2 := abs_le_of_sub k1
    have k3 := abs_sub (val C) (val (ma fm g t C))
    have t2 : (11 : ℝ) / 9007199254740992 + 1 / 2 ^ 200 ≤ 1 := by norm_num
    linarith only [k2, k3, hC4, hf7, t2]
  obtain ⟨fL, vL⟩ := ma_exact fm A.fg A.ft fd hp (big (by
    have := abs_add_le (val g * val t) (val (C - ma fm g t C))
    rw [gt] at this; linarith only [this, hd2, t1]))
  have eL : val (kcL fm t C g) = val (C - (C + g * t) + g * t) := by
    unfold kcL; rw [vL, add_val fe, hp.2, ed, add_comm]
  rw [← eL] at hse he
  rw [← ef] at hse
  have hLF : |val (kcL fm t C g)| ≤ |F| / 2 ^ 48 := by
    linarith only [he, hsF, hF]
  have hfF : |val (ma fm g t C)| ≤ 5 * |F| := by
    have k1 := abs_sub (val C + val g * val t) (val (kcL fm t C g))
    rw [← hse, add_sub_cancel_right, hse] at k1
    linarith only [k1, hsF, hLF, hF0]
  refine ⟨ff, fL, hse, hLF, hf7, hfF, hS, ?_⟩
  rcases A.cases with ⟨-, h1, h2, -⟩ | ⟨h, -⟩
  · left
    have hC : val C = 0 := by
      have := A.eC
      rw [h2, abs_zero, mul_zero, sub_zero] at this
      exact abs_nonpos_iff.1 this
    rw [vf, h1, hC, mul_zero, add_zero]
    exact roundAt_of_onGrid onGrid_zero
  · right
    have e : F = val (ma fm g t C) + val (kcL fm t C g) - (val C - C₀) - val g * (val t - κ * A₀) +
        val g * (κ * Real.arctan H) := by linear_combination A.eF - hse
    have k1 := abs_add_le (val (ma fm g t C) + val (kcL fm t C g) - (val C - C₀) -
      val g * (val t - κ * A₀)) (val g * (κ * Real.arctan H))
    rw [← e] at k1
    have k2 := abs_sub (val (ma fm g t C) + val (kcL fm t C g) - (val C - C₀)) (val g * (val t - κ * A₀))
    have k3 := abs_sub (val (ma fm g t C) + val (kcL fm t C g)) (val C - C₀)
    have k4 := abs_add_le (val (ma fm g t C)) (val (kcL fm t C g))
    have k5 : |val g * (val t - κ * A₀)| ≤ val t / 2 ^ 52 := by rw [abs_mul, g1, one_mul]; exact A.et
    have k6 : |val g * (κ * Real.arctan H)| ≤ κ * |H| := by
      rw [abs_mul, g1, one_mul, abs_mul, abs_of_pos hκ0]
      exact mul_le_mul_of_nonneg_left (Mathri.Real.abs_arctan_le H) hκ0.le
    have k7 := A.eC
    have h8 : 0.863 * |F| ≤ |val (ma fm g t C)| := by
      linarith only [k1, k2, k3, k4, k5, k6, k7, h, hS, hLF, A.t0, hC0, hF0]
    exact ⟨by linarith only [h8, hF], by linarith only [h8, h, hF0]⟩
where
  rnd200' (z : ℝ) : |Formats.BinaryInterchange.Model.roundAt fmt z - z| ≤
      1 / 9007199254740992 * |z| + 1 / 2 ^ 200 := weaken_η (roundAt_err z)

set_option maxHeartbeats 1000000 in
/-- **The sum** of a kernel is faithful: `ph` near `κ·z`, `x1` the small terms. -/
theorem kc_end {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    (hF : 1 / 2 ^ 61 ≤ |F|) {W : KcW} {fm : Bool} (hW : KcPoly W fm) {fh z ph x1 : Binary64}
    (ffh : Fin64 fh) (fz : Fin64 z) (fph : Fin64 ph) (fx : Fin64 x1) (hf7 : |val fh| ≤ 7)
    (hfF : |val fh| ≤ 5 * |F|)
    (hord : val fh = 0 ∨ (1 / 2 ^ 100 ≤ |val fh| ∧ κ * |H| ≤ 0.99 * |val fh|))
    (hz : |val z - val g * H| ≤ 6 / 2 ^ 53 * |H| + 1 / 2 ^ 380)
    (hph : |val ph - κ * val z| ≤ 2.6 / 2 ^ 53 * (κ * |val z|) + 1 / 2 ^ 190)
    (hx : |val x1 - (C₀ + val g * (κ * A₀) - val fh + κ * (val g * H) - val ph)| ≤ 0.37 / 2 ^ 53 * |F|)
    (hxs : |val x1| ≤ |F| / 2 ^ 40) :
    Fin64 ((fh + ph) + (ma fm (ph * (z * z)) (kcQ W fm (z * z)) x1 + ((fh - (fh + ph)) + ph))) ∧
      |val ((fh + ph) + (ma fm (ph * (z * z)) (kcQ W fm (z * z)) x1 + ((fh - (fh + ph)) + ph))) - F| ≤
        ulp F := by
  have hκ0 : 0 < κ := by linarith only [A.κ0]
  have hκ1 := A.κ1
  have hF7 := A.F4
  have hHF := A.HF
  have hH0 := A.H0
  have hHa := abs_nonneg H
  have aH : |val g * H| = |H| := by rw [abs_mul, A.g1, one_mul]
  have t380 : (1 : ℝ) / 2 ^ 380 ≤ 1 / 2 ^ 200 := by norm_num
  have hzb := abs_le_of_sub hz
  rw [aH] at hzb
  have hz1 : |val z| ≤ 0.0387 + 1 / 2 ^ 40 := by
    have t : (6 : ℝ) / 2 ^ 53 * 0.0387 + 1 / 2 ^ 380 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [hzb, hH0, t]
  have hz2 : |val z| ≤ 0.0388 := hz1.trans (by norm_num)
  have hκz : κ * |val z| ≤ κ * |H| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 200 := by
    have k1 := mul_le_mul_of_nonneg_left hzb hκ0.le
    have k2 := mul_le_mul_of_nonneg_right hκ1 (show (0 : ℝ) ≤ 1 / 2 ^ 380 by positivity)
    have k3 := mul_nonneg hκ0.le hHa
    linarith only [k1, k2, k3, t380]
  have hκz0 := mul_nonneg hκ0.le (abs_nonneg (val z))
  have hzF : κ * |val z| ≤ 1.0011 * |F| := by linarith only [hκz, hHF, hF]
  have hpb : |val ph| ≤ κ * |val z| * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 190 := by
    have := abs_le_of_sub hph
    rw [abs_mul, abs_of_pos hκ0] at this; linarith only [this, hκz0]
  have hp1 : |val ph| ≤ 1 / 20 := by
    have k1 := mul_le_mul hκ1 hz2 (abs_nonneg _) (by norm_num)
    have t : (0.0388 : ℝ) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 190 ≤ 1 / 20 := by norm_num
    have k2 := mul_le_mul_of_nonneg_right k1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 51 by positivity)
    linarith only [hpb, k2, t]
  -- Fast2Sum
  obtain ⟨fs, fe, hse, he, -⟩ := z2_f2s ffh fph (by linarith only [hf7]) (by linarith only [hp1])
    (hord.imp id fun h => ⟨h.1, by
      have t : (1 : ℝ) / 2 ^ 190 + 1 / 2 ^ 199 ≤ 1 / 2 ^ 120 := by norm_num
      have k1 := mul_nonneg hκ0.le hHa
      linarith only [hpb, hκz, h.1, h.2, t, k1]⟩)
  have he' : |val ((fh - (fh + ph)) + ph)| ≤ |F| / 2 ^ 45 := by
    have := abs_add_le (val fh) (val ph)
    linarith only [this, he, hfF, hpb, hzF, hF]
  -- the polynomial
  obtain ⟨fS, eS, bS⟩ := rn_mul fz fz hz2 hz2 (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rn_mul fph fS hp1 bS (by norm_num)
  obtain ⟨fP, bP, eP⟩ := hW z fz hz1
  obtain ⟨hc, hcb⟩ := kc_poly hκ0.le hF hz2 hzF hph (weaken_η eS) (weaken_η eT) bP eP
  generalize kcQ W fm (z * z) = P at fP bP hc hcb ⊢
  generalize ph * (z * z) = T at fT bT hc hcb ⊢
  obtain ⟨fr2, e2, br2⟩ := z2_sum_ma fm fT fP fx (bT.trans (by norm_num)) (bP.trans (by norm_num))
    (show |val x1| ≤ 1 by linarith only [hxs, hF7])
  obtain ⟨fL, e3, bL⟩ := rn_add fr2 fe br2 (show _ ≤ (1 : ℝ) by linarith only [he', hF7]) (by norm_num)
  have hE := kc_sum (H := val g * H) hκ0.le hF (by rw [aH]; exact hHF) (by rw [aH]; exact hH0)
    (by rw [aH]; exact hz) hκ1 hc hcb hse he' hx hxs e2 (weaken_η e3)
  have eF : C₀ + val g * (κ * A₀) + κ * Real.arctan (val g * H) = F := by
    have : Real.arctan (val g * H) = val g * Real.arctan H := by
      have g1 := A.g1
      rcases abs_cases (val g) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at g1
      · rw [g1, one_mul, one_mul]
      · rw [show val g = -1 by linarith only [g1], neg_one_mul, neg_one_mul, Real.arctan_neg]
    rw [this, A.eF]; ring
  rw [eF] at hE
  generalize ma fm T P x1 + ((fh - (fh + ph)) + ph) = L at *
  have ff := add_fin fs fL (by
    have := abs_sub_abs_le_abs_sub (val (fh + ph) + val L) F
    refine le_trans ?_ (show (2 : ℝ) ^ 4 ≤ 2 ^ (1023 : ℤ) by norm_num)
    linarith only [this, hE, hF7])
  refine ⟨ff, ?_⟩
  rw [add_val ff]
  refine faithful (hE.trans ?_)
  have := ulp_ge F
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_num] at this
  linarith only [this, abs_nonneg F]

/-- **The kernel of `atan2` is faithful**, for a low part `C·kl` of the constant. -/
theorem kcF_close {F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg 1 F H A₀ C₀ a b c t C g)
    (hq : 1 / 2 ^ 58 ≤ val a / val b) {W : KcW} {fm : Bool} (hW : KcPoly W fm) {kl : ℕ}
    (fkl : Fin64 (d64 kl)) (bkl : |val (d64 kl)| ≤ 1 / 2 ^ 53)
    (hC : |val C + val C * val (d64 kl) - C₀| ≤ |C₀| / 2 ^ 90) :
    Fin64 (kcF W kl fm a b c t C g) ∧ |val (kcF W kl fm a b c t C g) - F| ≤ ulp F := by
  have hF := A.F61 hq
  have hF7 := A.F4
  obtain ⟨fz, fR, fr, -, -, hz, hzz, -⟩ := kc_red A hq fm rfl rfl rfl
  obtain ⟨ffh, fL, hfL, hLF, hf7, hfF, hS, hord⟩ := kc_front A hF fm
  have hHF := A.HF
  rw [one_mul] at hzz hHF
  have hHa := abs_nonneg H
  have hC0 := abs_nonneg C₀
  unfold kcF
  dsimp only
  generalize kcZ fm a b c g = z at *
  generalize d64 wOne64 / kcD fm a b c g = R at *
  generalize kcR fm a b c g = r at *
  generalize kcL fm t C g = l at *
  generalize ma fm g t C = fh at *
  -- the low part of the constant angle
  have hCk : |val C * val (d64 kl)| ≤ |F| / 2 ^ 50 := by
    have h1 : |val C| ≤ 4.03 * |F| := by
      have := abs_le_of_sub A.eC; linarith only [this, hS, A.t0, hC0, abs_nonneg F]
    have := pm h1 bkl; linarith only [this, abs_nonneg F]
  have h1 := abs_add_le (val C * val (d64 kl)) (val l)
  obtain ⟨f0, e0⟩ := z2_ma_wide fm A.fC fkl fL (hCk.trans (by linarith only [hF7]))
    (by linarith only [h1, hCk, hLF, hF7])
  have b0 : |val (ma fm C (d64 kl) l)| ≤ |F| / 2 ^ 46 := by
    have := abs_le_of_sub e0; linarith only [this, h1, hCk, hLF, hF]
  have h0 : |val (ma fm C (d64 kl) l) - (C₀ + val g * (1 * A₀) - val fh)| ≤ 0.017 / 2 ^ 53 * |F| := by
    rw [show val (ma fm C (d64 kl) l) - (C₀ + val g * (1 * A₀) - val fh) =
      (val (ma fm C (d64 kl) l) - (val C * val (d64 kl) + val l)) +
        (val C + val C * val (d64 kl) - C₀) + val g * (val t - 1 * A₀) by linear_combination hfL]
    have k1 := abs_add_three (val (ma fm C (d64 kl) l) - (val C * val (d64 kl) + val l))
      (val C + val C * val (d64 kl) - C₀) (val g * (val t - 1 * A₀))
    have k2 : |val g * (val t - 1 * A₀)| ≤ val t / 2 ^ 60 := by
      rw [abs_mul, A.g1, one_mul]; exact A.et60
    linarith only [k1, k2, e0, h1, hCk, hLF, hC, hS, A.t0, hC0, hF]
  generalize ma fm C (d64 kl) l = x0 at *
  -- the small terms
  have hRr : |val R * val r| ≤ |F| / 2 ^ 49 := by
    rw [show val R * val r = (val z + val R * val r - val g * H) - (val z - val g * H) by ring]
    have := abs_sub (val z + val R * val r - val g * H) (val z - val g * H)
    linarith only [this, hzz, hz, hHF, hF]
  have h2 := abs_add_le (val R * val r) (val x0)
  obtain ⟨fx, ex⟩ := z2_ma_wide fm fR fr f0 (hRr.trans (by linarith only [hF7]))
    (by linarith only [h2, hRr, b0, hF7])
  refine kc_end A hF hW ffh fz fz fx hf7 hfF hord hz
    (by rw [one_mul, sub_self, abs_zero]; positivity) ?_ (by
      have := abs_le_of_sub ex; linarith only [this, h2, hRr, b0, hF])
  rw [show val (ma fm R r x0) - (C₀ + val g * (1 * A₀) - val fh + 1 * (val g * H) - val z) =
    (val (ma fm R r x0) - (val R * val r + val x0)) + (val x0 - (C₀ + val g * (1 * A₀) - val fh)) +
      (val z + val R * val r - val g * H) by ring]
  have k := abs_add_three (val (ma fm R r x0) - (val R * val r + val x0))
    (val x0 - (C₀ + val g * (1 * A₀) - val fh)) (val z + val R * val r - val g * H)
  linarith only [k, ex, h2, hRr, b0, h0, hzz, hF]

end Mathri.Atan2.Row
