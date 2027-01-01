/-
`Φ(-a)` for `mathri_ndtr_p5` with FMA (`Mathri.Special.Ndtr.F64.P5.Fma.big64F`): in every rounding mode within
`31·2^-53·Φ(-a)` and the least subnormal, for `2^-28 ≤ a ≤ 38.5` and `z ≥ 7/16` (`big64F_spec`), as
`Mathri.Special.Ndtr.big64_spec`.
-/
module

public import Mathri.Special.Ndtr.F64.P5.Fma.Fn
public import Mathri.Special.Ndtr.Spec
import Mathri.Special.F64.ErfcxFma.Spec
import Mathri.Special.Ndtr.F64.P5.Kernel
import all Mathri.Special.Ndtr.F64.P5.Kernel
import all Mathri.Special.Ndtr.F32.Kernel
import Mathri.Special.Real.ErfcxLip
import Mathri.F64.ModeDD
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Mode
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Ndtr.F64.P5.Fma

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Special.Ndtr Mathri.Special.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

private theorem mhalf_spec : Fin64 (f64w wMHalf) ∧ val (f64w wMHalf) = -(1 / 2) := by
  obtain ⟨f, v⟩ := of_decodes (w := wMHalf) (q := -(1 / 2)) (by unfold wMHalf; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

private theorem mquart_spec : Fin64 (f64w wMQuart) ∧ val (f64w wMQuart) = -(1 / 4) := by
  obtain ⟨f, v⟩ := of_decodes (w := wMQuart) (q := -(1 / 4)) (by unfold wMQuart; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- `a² = p + e` by an FMA. -/
private theorem sqF_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 28 ≤ val a) (h2 : val a ≤ 64) :
    Fin64 (mul64M m a a) ∧ Fin64 (fma64M m a a (-(mul64M m a a))) ∧
      val (mul64M m a a) + val (fma64M m a a (-(mul64M m a a))) = val a ^ 2 ∧
      |val (fma64M m a a (-(mul64M m a a)))| ≤ 1 / 2 ^ 52 * val a ^ 2 + 1 / 2 ^ 1000 := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have hs : val a * val a ≤ 64 * 64 := mul_le_mul h2 h2 ha0.le (by norm_num)
  have h60 : 1 / 2 ^ 60 ≤ |val a| := by rw [abs_of_pos ha0]; exact le_trans (by norm_num) h1
  have hsa : |val a * val a| = val a * val a := abs_of_pos (by positivity)
  obtain ⟨f1, f2, v⟩ := twoProdM' m fa fa (by rw [hsa]; exact hs.trans (by norm_num)) (.inr ⟨h60, h60⟩)
  obtain ⟨-, e⟩ := mulM_err m fa fa (by rw [hsa]; exact hs.trans (by norm_num))
  rw [hsa, show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at e
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  refine ⟨f1, f2, by change _ + val (ExecFloat.Binary.fma a a (-(ExecFloat.Binary.mul a a m)) m) = _; rw [v]; ring, ?_⟩
  change |val (ExecFloat.Binary.fma a a (-(ExecFloat.Binary.mul a a m)) m)| ≤ _
  rw [v, abs_sub_comm, pow_two]
  linarith only [e, hη]

/-- `C = H - H·(e/2)` against `X·e^(-e/2)`, on reals. -/
private theorem c_realF {H X Xt q g C : ℝ} (hX9 : 1 / 2 ^ 9 ≤ X) (hP : |H - X| ≤ 33 / 10 / 2 ^ 53 * X)
    (hXt : |Xt - X| ≤ 12 / 2 ^ 53 * X) (hq : |q| ≤ 1 / 2 ^ 42) (hg : |g + q| ≤ 1 / 2 ^ 52 * |q| + 1 / 2 ^ 1000)
    (hC : |C - (H * g + H)| ≤ 1 / 2 ^ 52 * |H * g + H| + 1 / 2 ^ 1000) :
    |C - Xt * Real.exp (-q)| ≤ 21 / 2 ^ 53 * (Xt * Real.exp (-q)) := by
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 110 := by norm_num
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hX9
  have hHa : |H| ≤ X * (1 + 1 / 2 ^ 50) := by
    have := abs_sub_abs_le_abs_sub H X
    rw [abs_of_pos hX] at this; linarith only [this, hP, hX]
  have hga : |g| ≤ 1 / 2 ^ 41 := by
    have := abs_sub_abs_le_abs_sub g (-q)
    rw [sub_neg_eq_add, abs_neg] at this; linarith only [this, hg, hq, h1000]
  have hHg : |H * g| ≤ X * (1 / 2 ^ 40) := by
    rw [abs_mul]
    refine (mul_le_mul hHa hga (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) hX.le
  have hHs : |H * g + H| ≤ X * (1 + 1 / 2 ^ 39) := by
    have := abs_add_le (H * g) H; linarith only [this, hHg, hHa, hX]
  have hHq : |H * g + H * q| ≤ X * (1 / 2 ^ 90) := by
    rw [← mul_add, abs_mul]
    have h3 : |g + q| ≤ 1 / 2 ^ 92 := by linarith only [hg, hq, h1000]
    refine (mul_le_mul hHa h3 (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) hX.le
  have h1 : |C - (H - H * q)| ≤ X * (21 / 10 / 2 ^ 53) := by
    have a1 := abs_add_le (C - (H * g + H)) (H * g + H * q)
    rw [show C - (H * g + H) + (H * g + H * q) = C - (H - H * q) by ring] at a1
    linarith only [a1, hC, hHs, hHq, h1000, hX9]
  have h2 : |(H - H * q) - X * (1 - q)| ≤ X * (34 / 10 / 2 ^ 53) := by
    rw [show (H - H * q) - X * (1 - q) = (H - X) - (H - X) * q by ring]
    have a1 := abs_sub (H - X) ((H - X) * q)
    have a2 : |(H - X) * q| ≤ 33 / 10 / 2 ^ 53 * X * (1 / 2 ^ 42) := by
      rw [abs_mul]; exact mul_le_mul hP hq (abs_nonneg _) (by positivity)
    linarith only [a1, a2, hP, hX]
  have he : |Real.exp (-q) - 1 + q| ≤ 1 / 2 ^ 84 := by
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := -q) (by rw [abs_neg]; linarith only [hq])
    rw [sub_neg_eq_add] at h3
    refine h3.trans ?_
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at h4
    rw [neg_sq]
    exact h4.trans (by norm_num)
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨d1, d2⟩ := abs_le.1 he
  have h3 : |X * (1 - q) - X * Real.exp (-q)| ≤ X * (1 / 2 ^ 84) := by
    rw [← mul_sub, abs_mul, abs_of_pos hX, abs_sub_comm,
      show Real.exp (-q) - (1 - q) = Real.exp (-q) - 1 + q by ring]
    exact mul_le_mul_of_nonneg_left he hX.le
  have hDp := Real.exp_pos (-q)
  have hD : Real.exp (-q) ≤ 1 + 1 / 2 ^ 41 := by linarith only [d2, q1]
  have hD1 : 1 - 1 / 2 ^ 41 ≤ Real.exp (-q) := by linarith only [d1, q2]
  have h4 : |X * Real.exp (-q) - Xt * Real.exp (-q)| ≤ X * (12 / 2 ^ 53 * (1 + 1 / 2 ^ 41)) := by
    rw [← sub_mul, abs_mul, abs_of_pos hDp, abs_sub_comm]
    refine (mul_le_mul hXt hD hDp.le (by positivity)).trans (le_of_eq (by ring))
  have hG : X * (1 - 1 / 2 ^ 40) ≤ Xt * Real.exp (-q) := by
    have a1 : X * (1 - 1 / 2 ^ 49) ≤ Xt := by linarith only [(abs_le.1 hXt).1, hX]
    refine le_trans ?_ (mul_le_mul a1 hD1 (by norm_num) (le_trans (by positivity) a1))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) hX.le
  have t1 := abs_sub_le C (H - H * q) (X * (1 - q))
  have t2 := abs_sub_le C (X * (1 - q)) (X * Real.exp (-q))
  have t3 := abs_sub_le C (X * Real.exp (-q)) (Xt * Real.exp (-q))
  linarith only [t1, t2, t3, h1, h2, h3, h4, hG, hX]

/-- Halving from `2^-700` on is exact. -/
private theorem half_exact (m : Mode) {v : Binary64} (fv : Fin64 v) (hlow : (1 : ℝ) / 2 ^ 700 ≤ val v)
    (hhi : val v ≤ 16) : Fin64 (mul64M m v (f64w wHalf64)) ∧ val (mul64M m v (f64w wHalf64)) = val v / 2 := by
  obtain ⟨hf, hv⟩ := half64_spec
  have hv0 : 0 < val v := lt_of_lt_of_le (by positivity) hlow
  have e : val v * val (f64w wHalf64) = val v / 2 := by rw [hv]; ring
  obtain ⟨n, k, hp, hn, he⟩ := onGrid_val fv
  have hk : -1073 ≤ k := by
    by_contra hc
    have h2 : |val v| < 2 ^ 53 * 2 ^ (-1073 : ℤ) := by
      rw [hp, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) k)]
      have a1 : |(n : ℝ)| < 2 ^ 53 := by exact_mod_cast hn
      have a2 : (2 : ℝ) ^ k ≤ 2 ^ (-1073 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact mul_lt_mul a1 a2 (zpow_pos (by norm_num) _) (by norm_num)
    rw [abs_of_pos hv0] at h2
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (-1073 : ℤ) ≤ 1 / 2 ^ 700 := by norm_num
    exact absurd (h2.trans_le h3) (not_lt.2 hlow)
  have hg : OnGrid (val v * val (f64w wHalf64)) := by
    rw [e, hp, show (n : ℝ) * 2 ^ k / 2 = n * 2 ^ (k - 1) by rw [zpow_sub₀ (by norm_num)]; norm_num; ring]
    exact onGrid_of_int n _ hn (by omega)
  obtain ⟨f, w⟩ := mulM_exact m fv hf (by
    rw [e, abs_of_pos (by positivity)]
    have : (8 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, hhi]) hg
  exact ⟨f, w.trans e⟩

set_option maxHeartbeats 1000000 in
/-- **`Φ(-a)`** for `z ≥ 7/16`, `a < 38.5`: in every mode, a relative `31·2^-53`, and the
least subnormal. -/
theorem big64F_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 28 ≤ val a)
    (h2 : val a ≤ 77 / 2) (hz : 7 / 16 ≤ val (mul64M m a (f64w wK)))
    (hzw : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits (mul64M m a (f64w wK))) :
    Fin64 (big64F m a (mul64M m a (f64w wK))) ∧
      |val (big64F m a (mul64M m a (f64w wK))) - ndtr (-val a)| ≤
        31 / 2 ^ 53 * ndtr (-val a) + 2 * η := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨zf, ze, z0, z1, -⟩ := z_spec m fa (le_trans (by norm_num) h1) (by linarith only [h2])
  set z := mul64M m a (f64w wK) with hzd
  have hzhi : val z < 109 / 4 := by linarith only [z1, h2]
  -- the word of `z`
  have hw63 : ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
    by_contra h; have := (val_word_sign z zf).2.1 (by omega); linarith only [this, z0]
  have hw2 : ExecFloat.Binary.toNatBits z < 0x403b400000000000 := by
    by_contra h
    have := le_mag zf z0.le (c := 0x403b400000000000) (by norm_num)
      (by unfold wordAbs; norm_num : wordAbs 0x403b400000000000 = 109 / 4)
      (by rw [Nat.mod_eq_of_lt hw63]; omega)
    linarith only [this, hzhi]
  obtain ⟨P1, P3, hX9⟩ := ecP_spec m zf (Nat.mod_eq_of_lt hw63) hzw hw2
  rw [abs_of_pos z0] at P3 hX9
  unfold big64F
  dsimp only
  rw [show bits64 z = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) from rfl]
  set Ph := ecP m Erfc.F64.Data.words (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))
  -- `a² = p + e`
  obtain ⟨g1, g2, e1, e2⟩ := sqF_spec m fa h1 (by linarith only [h2])
  set p := mul64M m a a
  set e := fma64M m a a (-p)
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
  have hs : val a ^ 2 ≤ 5929 / 4 := by
    have := pow_le_pow_left₀ ha0.le h2 2; norm_num at this ⊢; linarith only [this]
  have hl : 1 / 2 ^ 56 ≤ val a ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h1 2; norm_num at this ⊢; linarith only [this]
  have he : |val e| ≤ 1 / 2 ^ 41 := by linarith only [e2, hs, h1000]
  have he' : |val e| ≤ 1 / 2 ^ 52 * val a ^ 2 + 1 / 2 ^ 120 := by linarith only [e2, h1000]
  have hp1 : 1 / 2 ^ 57 ≤ val p := by
    have := (abs_le.1 he').2; norm_num at this hl ⊢; linarith only [this, hl, e1]
  have hp2 : val p ≤ 1483 := by
    have := (abs_le.1 he).1; norm_num at this ⊢; linarith only [this, hs, e1]
  -- `E`
  obtain ⟨-, q2⟩ := quart_exact m g1 (le_trans (by norm_num) hp1) (hp2.trans (by norm_num))
  have gq : OnGrid (val p / 4) := by rw [← q2]; exact onGrid_val (quart_exact m g1 (le_trans (by norm_num) hp1)
    (hp2.trans (by norm_num))).1
  have hp0 : 0 ≤ val p / 4 := by linarith only [hp1, show (0 : ℝ) ≤ 1 / 2 ^ 57 by positivity]
  obtain ⟨mqf, mqv⟩ := mquart_spec
  have epq : val p * val (f64w wMQuart) = -(val p / 4) := by rw [mqv]; ring
  obtain ⟨q1, nv⟩ := mulM_exact m g1 mqf (by
    rw [epq, abs_neg, abs_of_nonneg hp0]; exact le_trans (by linarith only [hp2]) (by norm_num : (1483 : ℝ) ≤ _))
    (by rw [epq]; exact onGrid_neg gq)
  rw [epq] at nv
  change Fin64 (mul64M m p (f64w wMQuart)) at q1
  change val (mul64M m p (f64w wMQuart)) = _ at nv
  obtain ⟨E1, E2, E3⟩ := expEF_spec tab512OK m q1 (by
    rw [nv, abs_neg, abs_of_nonneg hp0]; linarith only [hp2])
  rw [nv] at E2 E3
  set E := expEF T512 m (mul64M m p (f64w wMQuart))
  set W := Real.exp (-(val p / 4)) with hWd
  have hW0 : 0 < W := Real.exp_pos _
  have hW1 : W ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hp0])
  have hWl : (2 : ℝ) ^ (-540 : ℤ) ≤ W := by
    have e : (2 : ℝ) ^ (-540 : ℤ) = Real.exp (-(((540 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), zpow_neg]; norm_num
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_gt_d9
    push_cast
    linarith only [this, hp2]
  -- `C`
  set X := erfcx (val z) with hXd
  set Xt := erfcx (val a / √2) with hXtd
  have hX0 : 0 < X := erfcx_pos _
  have hX1 : X ≤ 1 := erfcx_le_one z0.le
  have hXt : |Xt - X| ≤ 12 / 2 ^ 53 * X := by
    have := abs_erfcx_add_sub_le (c := val z) (h := val a / √2 - val z) (δ := 3 / 2 ^ 53) hz
      (by norm_num) (by norm_num) (by rw [abs_sub_comm]; exact ze)
    rw [show val z + (val a / √2 - val z) = val a / √2 by ring] at this
    linarith only [this]
  have big : (100 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  obtain ⟨hf, hv⟩ := half64_spec
  obtain ⟨mf, mv⟩ := mhalf_spec
  have hea : |val e * (1 / 2)| ≤ 1 / 2 ^ 42 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [he]
  have hem : val e * val (f64w wMHalf) = -(val e * (1 / 2)) := by rw [mv]; ring
  obtain ⟨f1, k1⟩ := mulM_err m g2 mf (by rw [hem, abs_neg]; exact hea.trans (le_trans (by norm_num) big))
  rw [hem, abs_neg, sub_neg_eq_add] at k1
  replace k1 := k1.trans (add_le_add_right hη _)
  rw [hu] at k1
  change Fin64 (mul64M m e (f64w wMHalf)) at f1
  change |val (mul64M m e (f64w wMHalf)) + _| ≤ _ at k1
  have b1 : |val (mul64M m e (f64w wMHalf))| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (mul64M m e (f64w wMHalf))) (-(val e * (1 / 2)))
    rw [sub_neg_eq_add, abs_neg] at this
    linarith only [this, k1, hea, h1000]
  have b0 : |val Ph| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val Ph) X
    rw [abs_of_pos hX0] at this; linarith only [this, P3, hX1, hX0]
  have b2 : |val Ph * val (mul64M m e (f64w wMHalf)) + val Ph| ≤ 4 := by
    have h3 := abs_add_le (val Ph * val (mul64M m e (f64w wMHalf))) (val Ph)
    have h4 : |val Ph * val (mul64M m e (f64w wMHalf))| ≤ 2 * 1 := by
      rw [abs_mul]; exact mul_le_mul b0 b1 (abs_nonneg _) (by norm_num)
    linarith only [h3, h4, b0]
  obtain ⟨f4, vC⟩ := fmaM_val m P1 f1 P1 (b2.trans (le_trans (by norm_num) big))
  have k4 := roundAtM_err m (val Ph * val (mul64M m e (f64w wMHalf)) + val Ph)
  rw [← vC] at k4
  replace k4 := k4.trans (add_le_add_right hη _)
  rw [hu] at k4
  have hC := c_realF hX9 P3 hXt hea k1 k4
  change Fin64 (fma64M m Ph (mul64M m e (f64w wMHalf)) Ph) at f4
  change |val (fma64M m Ph (mul64M m e (f64w wMHalf)) Ph) - _| ≤ _ at k4
  change |val (fma64M m Ph (mul64M m e (f64w wMHalf)) Ph) - _| ≤ _ at hC
  set C := fma64M m Ph (mul64M m e (f64w wMHalf)) Ph
  set Q := Xt * Real.exp (-(val e * (1 / 2))) with hQd
  have hXt0 : 0 < Xt := erfcx_pos _
  have hQ0 : 0 < Q := mul_pos hXt0 (Real.exp_pos _)
  have hCa : |val C| ≤ 7 := by
    have := abs_sub_abs_le_abs_sub (val C) (val Ph * val (mul64M m e (f64w wMHalf)) + val Ph)
    linarith only [this, k4, b2, h1000]
  have hQl : 1 / 2 ^ 10 ≤ Q := by
    have a1 : Real.exp (-(val e * (1 / 2))) ≥ 9 / 10 := by
      have := Real.add_one_le_exp (-(val e * (1 / 2)))
      linarith only [this, (abs_le.1 hea).2]
    have a2 : 1 / 513 ≤ Xt := by
      have a3 := (abs_le.1 hXt).1
      linarith only [a3, hX9]
    have := mul_le_mul a2 a1 (by norm_num) hXt0.le
    linarith only [this]
  -- the products
  have hEa : |val E| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val E) W
    rw [abs_of_pos hW0] at this; linarith only [this, E2, hW1]
  have hWQ : (2 : ℝ) ^ (-540 : ℤ) * (1 / 2 ^ 10) ≤ W * Q := mul_le_mul hWl hQl (by norm_num) hW0.le
  have htiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (W * Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hWQ (by positivity)); norm_num
  have r1 := rel_mul hW0.le hQ0.le (by norm_num) E2 hC
  have c1 : |val E * val C| ≤ 14 := by
    rw [abs_mul]
    have := mul_le_mul hEa hCa (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨m1, m2⟩ := mulM_err m E1 f4 (c1.trans (le_trans (by norm_num) big))
  replace m2 := m2.trans (add_le_add_right hη _)
  rw [hu] at m2
  have hWQ0 : 0 < W * Q := mul_pos hW0 hQ0
  have r2 := rel_rnd hWQ0.le r1 m2
  have r3 : |val (ExecFloat.Binary.mul E C m) - W * Q| ≤ 256 / 10 / 2 ^ 53 * (W * Q) := by
    norm_num at r2 htiny ⊢; linarith only [r2, htiny, hWQ0]
  have c2 : |val (ExecFloat.Binary.mul E C m)| ≤ 15 := by
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul E C m)) (val E * val C)
    linarith only [this, m2, c1, h1000]
  have hElow : (1 : ℝ) / 2 ^ 700 ≤ val E := by
    have h := (abs_le.1 E2).1
    have h7 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 * 2 ^ (-540 : ℤ) := by norm_num
    have h8 := hWl
    generalize (2 : ℝ) ^ (-540 : ℤ) = K at h7 h8
    linarith only [h, h7, h8, hW0]
  obtain ⟨m3, m4⟩ := half_exact m E1 hElow (by linarith only [(abs_le.1 hEa).2])
  have r6 : |val (mul64M m E (f64w wHalf64)) - W / 2| ≤ 5 / 2 ^ 54 * (W / 2) := by
    rw [m4, show val E / 2 - W / 2 = (val E - W) * (1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [E2]
  have r7 := rel_mul hWQ0.le (by positivity : 0 ≤ W / 2) (by norm_num) r3 r6
  have c4 : |val (ExecFloat.Binary.mul E C m) * val (mul64M m E (f64w wHalf64))| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, m4, abs_div, abs_two]
    have := mul_le_mul c2 (by linarith only [hEa] : |val E| / 2 ≤ 1) (by positivity) (by norm_num)
    exact this.trans (by norm_num)
  obtain ⟨ff, hl'⟩ := mulM_err m m1 m3 c4
  refine ⟨ff, ?_⟩
  have hG : ndtr (-val a) = W * Q * (W / 2) := by
    rw [ndtr_neg_eq, hQd, hWd, ← hXtd]
    have : Real.exp (-(val a ^ 2 / 2)) = Real.exp (-(val p / 4)) * Real.exp (-(val p / 4)) *
        Real.exp (-(val e * (1 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith only [e1]
    rw [this]; ring
  rw [hu] at hl'
  have hG0 : 0 < W * Q * (W / 2) := by positivity
  have r8 := rel_rnd hG0.le r7 hl'
  rw [hG]
  refine r8.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right (by norm_num) hG0.le

end Mathri.Special.Ndtr.F64.P5.Fma
