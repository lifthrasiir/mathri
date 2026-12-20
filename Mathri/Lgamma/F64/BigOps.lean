/-
Steps of `Mathri.Lgamma.lgBigZ`: rounded operations up to `2^1000` (`addW`, `mulW`), TwoProduct up
to `2^500` (`tpW`), the scale `P` (`bgP_spec`), `Lh - 1` (`sub_one_exact`), the corrections `bgC`
(`bgC_spec`).
-/
module

public import Mathri.Lgamma.F64.BigFn
import Mathri.Tgamma.F64.DD
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow (pdTP)
open Mathri.Tgamma (wHalf64 rerr tg_consts)

set_option exponentiation.threshold 2000

theorem addW {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a| + |val b| ≤ 2 ^ 1000) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ (|val a| + |val b|) / 2 ^ 53 + 1 / 2 ^ 1000 := by
  have hs := abs_add_le (val a) (val b)
  have f : Fin64 (a + b) := add_fin fa fb (by
    have : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hs, h, this])
  refine ⟨f, ?_⟩
  rw [add_val f]
  have := rerr (val a + val b)
  have k := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [this, k]

theorem subW {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a| + |val b| ≤ 2 ^ 1000) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ (|val a| + |val b|) / 2 ^ 53 + 1 / 2 ^ 1000 := by
  have hs := abs_sub (val a) (val b)
  have f : Fin64 (a - b) := sub_fin fa fb (by
    have : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hs, h, this])
  refine ⟨f, ?_⟩
  rw [sub_val f]
  have := rerr (val a - val b)
  have k := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  linarith only [this, k]

theorem mulW {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a| * |val b| ≤ 2 ^ 1000) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ |val a| * |val b| / 2 ^ 53 + 1 / 2 ^ 1000 := by
  have hs : |val a * val b| = |val a| * |val b| := abs_mul _ _
  have f : Fin64 (a * b) := mul_fin fa fb (by
    have : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hs, h, this])
  refine ⟨f, ?_⟩
  rw [mul_val f]
  have := rerr (val a * val b)
  rw [hs] at this
  linarith only [this]

/-- **TwoProduct**, exact, for `2^-400 ≤ |a| ≤ 2^500`, `2^-400 ≤ |b| ≤ 2^11`. -/
theorem tpW (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : 1 / 2 ^ 400 ≤ |val a|) (ha : |val a| ≤ 2 ^ 500) (hb0 : 1 / 2 ^ 400 ≤ |val b|)
    (hb : |val b| ≤ 2 ^ 11) :
    Fin64 (a * b) ∧ Fin64 (pdTP nf a b (a * b)) ∧
      val (pdTP nf a b (a * b)) = val a * val b - val (a * b) := by
  have hab : |val a * val b| ≤ 2 ^ 511 := by
    rw [abs_mul]
    have := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  cases nf
  · have hbig : (2 : ℝ) ^ 520 ≤ 2 ^ (1023 : ℤ) := by norm_num
    have hf : Fin64 (a * b) := mul_fin fa fb (hab.trans (by linarith only [hbig]))
    have hv := mul_val hf
    have hn := val_neg hf
    have herr := rerr (val a * val b)
    have hR : |val (a * b)| ≤ 2 ^ 512 := by
      rw [hv]
      have := abs_le_of_sub herr
      linarith only [hab, this]
    have hg : OnGrid (val a * val b + val (-(a * b))) := by
      rw [hn, hv, ← sub_eq_add_neg]
      have := mul_err_onGrid (onGrid_val fa) (onGrid_val fb) (Ea := -400) (Eb := -400)
        (by rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by norm_num]; exact ha0)
        (by rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by norm_num]; exact hb0) (by norm_num)
      have := onGrid_neg this
      rwa [neg_sub] at this
    have hff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb (neg_fin hf) (by
      rw [hn, ← sub_eq_add_neg]
      have := abs_sub (val a * val b) (val (a * b))
      linarith only [hab, hR, this, hbig])
    refine ⟨hf, hff, ?_⟩
    show val (ExecFloat.Binary.fma a b (-(a * b))) = _
    rw [fma_exact hff hg, hn]; ring
  · have e1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 400 := by norm_num
    have e2 : (2 : ℝ) ^ 11 ≤ 2 ^ (500 : ℤ) := by norm_num
    have e3 : (2 : ℝ) ^ 500 = 2 ^ (500 : ℤ) := by norm_num
    exact dkP_spec fa fb (e1.trans ha0) (ha.trans e3.le) (e1.trans hb0) (hb.trans e2)
      (hab.trans (by norm_num))

theorem ltd {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    decide (a < b) = true ↔ val a < val b := by
  rw [decide_eq_true_iff]; exact lt_iff ha hb

theorem one_c : Fin64 (f64w wOne64) ∧ val (f64w wOne64) = ((1 : ℚ) : ℝ) := of_decodes (by decide +kernel)

theorem bg_consts :
    (Fin64 (f64w wP500) ∧ val (f64w wP500) = ((2 : ℚ) ^ 500 : ℚ)) ∧
    (Fin64 (f64w wM520) ∧ val (f64w wM520) = ((1 : ℚ) / 2 ^ 520 : ℚ)) ∧
    (Fin64 (f64w wP520) ∧ val (f64w wP520) = ((2 : ℚ) ^ 520 : ℚ)) ∧
    (Fin64 (f64w wMHalf) ∧ val (f64w wMHalf) = (-1 / 2 : ℚ)) ∧
    (Fin64 (f64w wBgC0) ∧ val (f64w wBgC0) = (8277062471433908 / 2 ^ 53 : ℚ)) ∧
    (Fin64 (f64w wA12) ∧ val (f64w wA12) = (6004799503160661 / 2 ^ 56 : ℚ)) ∧
    (Fin64 (f64w wA360) ∧ val (f64w wA360) = (6405119470038039 / 2 ^ 61 : ℚ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel)⟩

/-- **The scale**: `P = 2^k`, `Q = 2^-k`, `k ∈ {0, -520}`, `2^-20 ≤ y·P ≤ 2^500`. -/
theorem bgP_spec {y : Binary64} (fy : Fin64 y) (h1 : 184 ≤ val y) (h2 : val y < 2 ^ 1015) :
    ∃ k : ℤ, (k = 0 ∨ k = -520) ∧ Fin64 (bgP y) ∧ val (bgP y) = 2 ^ k ∧
      Fin64 (bgQ y) ∧ val (bgQ y) = 2 ^ (-k) ∧ 1 / 2 ^ 20 ≤ val y * 2 ^ k ∧
      val y * 2 ^ k ≤ 2 ^ 500 := by
  obtain ⟨⟨f5, v5⟩, ⟨fm, vm⟩, ⟨fp, vp⟩, -⟩ := bg_consts
  obtain ⟨f1, v1⟩ := one_c
  unfold bgP bgQ bgBig
  by_cases hb : val (f64w wP500) < val y
  · rw [(ltd f5 fy).2 hb]
    simp only [↓reduceIte]
    refine ⟨-520, Or.inr rfl, fm, by rw [vm]; norm_num, fp, by rw [vp]; norm_num, ?_, ?_⟩
    · rw [v5] at hb; push_cast at hb
      have : (1 : ℝ) / 2 ^ 20 = 2 ^ 500 * 2 ^ (-520 : ℤ) := by norm_num
      rw [this]; exact mul_le_mul_of_nonneg_right hb.le (two_zpow_pos _).le
    · have : (2 : ℝ) ^ 1015 * 2 ^ (-520 : ℤ) ≤ 2 ^ 500 := by norm_num
      exact le_trans (mul_le_mul_of_nonneg_right h2.le (two_zpow_pos _).le) this
  · have hb' : decide (f64w wP500 < y) = false := by
      rw [Bool.eq_false_iff]; intro h; exact hb ((ltd f5 fy).1 h)
    rw [hb']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [v5] at hb; push_cast at hb
    refine ⟨0, Or.inl rfl, f1, by rw [v1]; norm_num, f1, by rw [v1]; norm_num, ?_, ?_⟩
    · rw [zpow_zero, mul_one]; linarith only [h1]
    · rw [zpow_zero, mul_one]; linarith only [hb]

/-- `y·P` is exact. -/
theorem scale_exact {y P : Binary64} (fy : Fin64 y) (fP : Fin64 P) {k : ℤ} (hP : val P = 2 ^ k)
    (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y|) (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y * 2 ^ k|)
    (h3 : |val y * 2 ^ k| ≤ 2 ^ 1000) :
    Fin64 (y * P) ∧ val (y * P) = val y * 2 ^ k := by
  have f : Fin64 (y * P) := mul_fin fy fP (by
    rw [hP]; have : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [h3, this])
  refine ⟨f, ?_⟩
  rw [mul_val f, hP, roundAt_mul_two_zpow k h1 h2, roundAt_of_onGrid (onGrid_val fy)]

/-- `L - 1` is exact for `4 ≤ L ≤ 1000`. -/
theorem sub_one_exact {L : Binary64} (fL : Fin64 L) (h1 : 4 ≤ val L) (h2 : val L ≤ 1000) :
    Fin64 (L - f64w wOne64) ∧ val (L - f64w wOne64) = val L - 1 := by
  obtain ⟨f1, v1⟩ := one_c
  have v1' : val (f64w wOne64) = 1 := by rw [v1]; norm_num
  have hL0 : val L ≠ 0 := by linarith only [h1]
  obtain ⟨E, hE1, hE2⟩ := exists_binade hL0
  rw [abs_of_pos (by linarith only [h1])] at hE1 hE2
  have hE3 : 2 < E + 1 := by
    have : (2 : ℝ) ^ (2 : ℤ) < 2 ^ (E + 1) := by
      have : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
      linarith only [this, h1, hE2]
    exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
  have hE4 : E < 10 := by
    have : (2 : ℝ) ^ E < 2 ^ (10 : ℤ) := by
      have : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
      linarith only [this, h2, hE1]
    exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
  have hg := Mathri.Tgamma.sub_int_grid (onGrid_val fL) (M := 1) (E := E) (by omega) (by omega)
    (fun _ => by rw [abs_of_pos (by linarith only [h1])]; exact hE1)
    (by push_cast; rw [abs_of_pos (by linarith only [h1] : (0 : ℝ) < val L - 1)]
        linarith only [hE2])
  push_cast at hg
  have f : Fin64 (L - f64w wOne64) := sub_fin fL f1 (by
    rw [v1', abs_of_pos (by linarith only [h1])]
    have : (1000 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [h2, this])
  exact ⟨f, by rw [sub_val f, v1', roundAt_of_onGrid hg]⟩

/-- **The corrections**: `bgC y` within `2^-60` of `1/(12y) - 1/(360y³)`, for `y ≥ 184`. -/
theorem bgC_spec {y : Binary64} (fy : Fin64 y) (h1 : 184 ≤ val y) :
    Fin64 (bgC y) ∧
      |val (bgC y) - (1 / (12 * val y) - 1 / (360 * val y ^ 3))| ≤ 1 / 2 ^ 60 ∧
      |val (bgC y)| ≤ 1 / 2 ^ 10 := by
  obtain ⟨f1, v1⟩ := one_c
  obtain ⟨-, -, -, -, -, ⟨fa, va⟩, ⟨fb, vb⟩⟩ := bg_consts
  have v1' : val (f64w wOne64) = 1 := by rw [v1]; norm_num
  have hη := η_le
  set Y := val y with hY
  have hY0 : 0 < Y := by linarith only [h1]
  set w := 1 / Y with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 / 184 := by rw [hw]; exact one_div_le_one_div_of_le (by norm_num) h1
  have hA : |(1 : ℝ)| ≤ 1 := by norm_num
  have hu : u = 1 / 2 ^ 53 := u_val
  -- q
  obtain ⟨fq, eq, -⟩ := rn_div f1 fy (A := 1) (by rw [v1']; norm_num) (by linarith only [h1])
    (by norm_num)
  rw [v1', ← hw, abs_of_pos hw0, hu] at eq
  set q := f64w wOne64 / y with hqd
  have eq' : |val q - w| ≤ 1 / 2 ^ 60 := by linarith only [eq, hη, hw1]
  have bw : |w| ≤ 1 / 184 := by rw [abs_of_pos hw0]; exact hw1
  have bq : |val q| ≤ 1 / 64 := by have := abs_le_of_sub eq'; linarith only [this, bw]
  -- qq
  obtain ⟨fqq, eqq, -⟩ := rn_mul fq fq bq bq (by norm_num)
  have m2 := err_mul eq' eq' bw bq
  have eqq' := err_rnd (U := u) (by rw [hu]; norm_num) eqq m2
  have bww : |w * w| ≤ 1 / 184 ^ 2 := by rw [abs_mul]; nlinarith only [bw, abs_nonneg w]
  rw [hu] at eqq'
  have e2 : |val (q * q) - w * w| ≤ 1 / 2 ^ 65 := by linarith only [eqq', bww, hη]
  have bqq : |val (q * q)| ≤ 1 / 2 ^ 14 := by
    have := abs_le_of_sub e2; linarith only [this, bww]
  -- t
  have cA : |val (f64w wA360) - 1 / 360| ≤ 1 / 2 ^ 61 := by rw [vb]; norm_num
  have bA : |val (f64w wA360)| ≤ 1 / 100 := by rw [vb]; norm_num
  obtain ⟨ft, et, -⟩ := rn_mul fqq fb bqq bA (by norm_num)
  have m3 := err_mul e2 cA bww bA
  have et' := err_rnd (U := u) (by rw [hu]; norm_num) et m3
  rw [hu] at et'
  have bww3 : |w * w * (1 / 360)| ≤ 1 / 184 ^ 2 / 360 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 360)]; linarith only [bww]
  have e3 : |val (q * q * f64w wA360) - w * w * (1 / 360)| ≤ 1 / 2 ^ 70 := by
    linarith only [et', bww3, hη]
  have bt : |val (q * q * f64w wA360)| ≤ 1 / 2 ^ 20 := by
    have := abs_le_of_sub e3; linarith only [this, bww3]
  -- uu
  have cB : |val (f64w wA12) - 1 / 12| ≤ 1 / 2 ^ 57 := by rw [va]; norm_num
  have bB : |val (f64w wA12)| ≤ 1 / 10 := by rw [va]; norm_num
  obtain ⟨fu, eu, -⟩ := rn_sub fa ft bB bt (by norm_num)
  rw [hu] at eu
  have e4 : |val (f64w wA12 - q * q * f64w wA360) - (1 / 12 - w * w * (1 / 360))| ≤ 1 / 2 ^ 55 := by
    have k1 := abs_sub (val (f64w wA12)) (val (q * q * f64w wA360))
    have k2 : |val (f64w wA12) - val (q * q * f64w wA360) - (1 / 12 - w * w * (1 / 360))| ≤
        1 / 2 ^ 57 + 1 / 2 ^ 70 := by
      have e : val (f64w wA12) - val (q * q * f64w wA360) - (1 / 12 - w * w * (1 / 360)) =
          (val (f64w wA12) - 1 / 12) - (val (q * q * f64w wA360) - w * w * (1 / 360)) := by ring
      rw [e]; have := abs_sub (val (f64w wA12) - 1 / 12) (val (q * q * f64w wA360) - w * w * (1 / 360))
      linarith only [this, cB, e3]
    have k3 := abs_sub_le (val (f64w wA12 - q * q * f64w wA360))
      (val (f64w wA12) - val (q * q * f64w wA360)) (1 / 12 - w * w * (1 / 360))
    linarith only [k1, k2, k3, eu, bB, bt, hη]
  have bu : |val (f64w wA12 - q * q * f64w wA360)| ≤ 1 / 10 := by
    have := abs_le_of_sub e4
    have : |(1 : ℝ) / 12 - w * w * (1 / 360)| ≤ 1 / 12 := by
      rw [abs_le]; constructor <;> nlinarith only [bww, abs_nonneg (w * w), le_abs_self (w * w),
        neg_abs_le (w * w)]
    linarith
  -- c
  obtain ⟨fc, ec, -⟩ := rn_mul fq fu bq bu (by norm_num)
  have m5 := err_mul eq' e4 bw bu
  have ec' := err_rnd (U := u) (by rw [hu]; norm_num) ec m5
  rw [hu] at ec'
  have bwt : |w * (1 / 12 - w * w * (1 / 360))| ≤ 1 / 184 / 10 := by
    rw [abs_mul]
    have : |(1 : ℝ) / 12 - w * w * (1 / 360)| ≤ 1 / 10 := by
      rw [abs_le]; constructor <;> nlinarith only [bww, abs_nonneg (w * w), le_abs_self (w * w),
        neg_abs_le (w * w)]
    nlinarith only [this, bw, abs_nonneg w, abs_nonneg ((1 : ℝ) / 12 - w * w * (1 / 360))]
  have etgt : w * (1 / 12 - w * w * (1 / 360)) = 1 / (12 * Y) - 1 / (360 * Y ^ 3) := by
    rw [hw]; field_simp
  unfold bgC
  dsimp only
  rw [← hqd]
  rw [etgt] at ec' bwt
  refine ⟨fc, by linarith only [ec', bwt, hη], ?_⟩
  have := abs_le_of_sub (show |val (q * (f64w wA12 - q * q * f64w wA360)) -
    (1 / (12 * Y) - 1 / (360 * Y ^ 3))| ≤ 1 / 2 ^ 60 by linarith only [ec', bwt, hη])
  linarith only [this, bwt]

end Mathri.Lgamma
