/-
The quotient of the compensated row kernel of the binary64 `p0` (`Mathri.Atan2.F64.P0.RowFn`) in floating
point, on the arguments `RowArg` of a row: `z` is near `g·H` and `z + R·r` closer (`kc_red`), exactly
rounded for the centre `0`, where the quotient is the whole result.
-/
module

public import Mathri.Atan2.F64.P0.RowFn
public import Mathri.Atan2.Row.Arg
import Mathri.Atan2.F64.P0.RowReal
import Mathri.Atan2.F64.CR.ZRed
import Mathri.Atan2.F64.CR.ZRedN
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 Mathri.Atan2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The constant of the quadrant is `0` or not small. -/
theorem RowArg.C_ge {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g) :
    C₀ = 0 ∨ κ * (Real.pi / 2) ≤ |C₀| := by
  obtain ⟨n, hn⟩ := A.nC
  have hκ : 0 < κ := by linarith only [A.κ0]
  rcases eq_or_ne n 0 with h | h
  · left; rw [hn, h, Int.cast_zero, zero_mul]
  · right
    rw [hn, abs_mul, abs_of_pos (mul_pos hκ (by positivity : 0 < Real.pi / 2))]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    exact le_mul_of_one_le_left (mul_pos hκ (by positivity : 0 < Real.pi / 2)).le this

/-- `F` is not small, for a quotient of at least `2^-58`. -/
theorem RowArg.F61 {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    (hq : 1 / 2 ^ 58 ≤ val a / val b) : 1 / 2 ^ 61 ≤ |F| := by
  have h0 := A.κ0
  rcases A.cases with ⟨c0, -, -, -, h1⟩ | ⟨-, h1⟩
  · have e : H = val a / val b := by rw [A.eH, c0, zero_mul, zero_mul, sub_zero, zero_add]
    have k := mul_le_mul h0 (hq.trans (le_abs_self _)) (by positivity) (by linarith only [h0])
    rw [← e] at k
    linarith only [k, h1]
  · rcases A.C_ge with hC | hC
    swap
    · have k := mul_le_mul h0 (show (1 : ℝ) ≤ Real.pi / 2 by linarith only [Real.pi_gt_three])
        (by norm_num) (by linarith only [h0])
      linarith only [k, hC, h1, A.t0]
    rcases A.gc.ge with h | h
    · -- the centre `0`
      have e : H = val a / val b := by rw [A.eH, h, zero_mul, zero_mul, sub_zero, zero_add]
      have eF := A.eF
      rw [hC, zero_add, A.eA, h, Real.arctan_zero, zero_add, e] at eF
      have hq0 : 0 < val a / val b := lt_of_lt_of_le (by positivity) hq
      have hq1 : val a / val b ≤ 1 := by
        rw [div_le_one (lt_of_lt_of_le (by positivity) A.b0)]; exact A.ab
      have hA : val a / val b / 2 ≤ Real.arctan (val a / val b) := by
        refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hq0.le)
        exact div_le_div_of_nonneg_left hq0.le (by positivity) (by nlinarith only [hq0, hq1])
      rw [eF, abs_mul, A.g1, one_mul]
      have k := mul_le_mul h0 hA (by positivity) (by linarith only [h0])
      refine le_trans ?_ (le_abs_self _)
      linarith only [k, hq]
    · have hc1 := A.c1
      have hc0 := A.c0
      rw [abs_of_nonneg hc0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h
      have hA : val c / 2 ≤ A₀ := by
        rw [A.eA]
        refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hc0)
        exact div_le_div_of_nonneg_left hc0 (by positivity) (by nlinarith only [hc0, hc1])
      have k := mul_le_mul h0 hA (by linarith only [hc0]) (by linarith only [h0])
      have k2 := (abs_le.1 A.et60).1
      linarith only [k, k2, h, h1, A.t0, abs_nonneg C₀]

set_option maxHeartbeats 1000000 in
/-- **The quotient.** -/
theorem kc_red {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64} (A : RowArg κ F H A₀ C₀ a b c t C g)
    (hq : 1 / 2 ^ 58 ≤ val a / val b) (fm : Bool) {z R r : Binary64} (hz : z = kcZ fm a b c g)
    (hR : R = d64 wOne64 / kcD fm a b c g) (hr : r = kcR fm a b c g) :
    Fin64 z ∧ Fin64 R ∧ Fin64 r ∧ |val R| ≤ 2 ^ 602 ∧ |val r| ≤ 2 ^ 610 ∧
      |val z - val g * H| ≤ 6 / 2 ^ 53 * |H| + 1 / 2 ^ 380 ∧
      κ * |val z + val R * val r - val g * H| ≤ 0.35 / 2 ^ 53 * |F| ∧
      (fm = false → val z = 0 ∨ 1 / 2 ^ 118 ≤ |val z|) := by
  have hF61 := A.F61 hq
  have hb : 0 < val b := lt_of_lt_of_le (by positivity) A.b0
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / val b := ⟨_, rfl⟩
  have hib : i * val b = 1 := by rw [hi]; field_simp
  have hi1 : i ≤ 2 ^ 600 := by
    rw [hi, div_le_iff₀ hb]
    have := mul_le_mul_of_nonneg_left A.b0 (show (0 : ℝ) ≤ 2 ^ 600 by positivity)
    rwa [mul_one_div, div_self (by positivity)] at this
  have S : Sc (val b) i := ⟨hb, hib, hi1, A.b1⟩
  have hi0 := S.i0
  have eQ : val a / val b = val a * i := by rw [hi]; ring
  rw [eQ] at hq
  have hq60 : 1 / 2 ^ 60 ≤ val a * i := le_trans (by norm_num) hq
  have hQ0 : 0 < val a * i := lt_of_lt_of_le (by positivity) hq
  have hQ1 : val a * i ≤ 1 := by
    have := mul_le_mul_of_nonneg_right A.ab hi0.le; linarith only [this, hib]
  have hcQ0 : 0 ≤ val c * (val a * i) := mul_nonneg A.c0 hQ0.le
  have hcQ1 : val c * (val a * i) ≤ 1 := by
    have := mul_le_mul A.c1 hQ1 hQ0.le (by norm_num); linarith only [this]
  obtain ⟨fnh, vnh, hn0⟩ := z2_nh_row fm S A.b0 A.fc A.fa A.fb A.ab hq60 A.gc A.c0 A.c1 A.sp
  obtain ⟨fdh, -, hdB, ed, -⟩ := z2_den' S A.b0 fm A.fc A.fa A.fb A.ab hq60 A.c0 A.c1 A.gc
  have hzero : val c = 0 → val (z2Nh c a b fm) = val a ∧ val (z2Dh c a b fm) = val b := fun h => by
    refine ⟨?_, z2_dh_zero fm A.fc A.fa A.fb h ?_⟩
    · rw [vnh, h, zero_mul, sub_zero]; exact roundAt_of_onGrid (onGrid_val A.fa)
    · rw [abs_of_pos hb]; exact A.b1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  unfold kcR at hr
  rw [← hz] at hr
  unfold kcZ at hz
  rw [← hR] at hz
  unfold kcD at hR hr
  generalize z2Nh c a b fm = nh at *
  generalize z2Dh c a b fm = dh at *
  -- the reals
  obtain ⟨n, hn⟩ : ∃ n, n = (val a - val c * val b) * i := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + val c * (val a * i) := ⟨_, rfl⟩
  rw [← hn] at hn0
  rw [← hd] at ed
  have hd1 : 1 ≤ d := by linarith only [hd, hcQ0]
  have hd2 : d ≤ 2 := by linarith only [hd, hcQ1]
  have hd0 : 0 < d := by linarith only [hd1]
  have eH : H = n / d := by
    have e1 : d = (val c * val a + val b) * i := by rw [hd]; linear_combination -hib
    rw [A.eH, hn, e1, mul_div_mul_right _ _ hi0.ne']
  have hnH : |n| = |H| * d := by rw [eH, abs_div, abs_of_pos hd0]; field_simp
  have hn1 : |n| ≤ 1 := by
    rw [hnH]
    have := mul_le_mul A.H0 hd2 hd0.le (by norm_num)
    exact this.trans (by norm_num)
  have en : |val nh * i - n| ≤ 1 / 9007199254740992 * |n| + 1 / 2 ^ 400 := by
    have : Rn (val nh) (val a - val c * val b) := by unfold Rn; rw [vnh]; exact roundAt_err _
    have := this.sc hi0.le hi1
    rwa [← hn] at this
  rw [abs_of_pos hd0] at ed
  have ed' : |val dh * i - d| ≤ 1.51 / 2 ^ 53 * d + 2 / 2 ^ 400 := by linarith only [ed]
  -- `D`
  have g1 := A.g1
  have hgr : val g = 1 ∨ val g = -1 := by
    rcases abs_cases (val g) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at g1
    · exact .inl g1
    · exact .inr (by linarith only [g1])
  have hg0 : val g ≠ 0 := by rcases hgr with h | h <;> rw [h] <;> norm_num
  have hdh0 : 0 < val dh := lt_of_lt_of_le hb hdB
  have hdi1 : 1 ≤ val dh * i := by
    have := mul_le_mul_of_nonneg_right hdB hi0.le; linarith only [this, hib]
  have hdi2 : val dh * i ≤ 3 := by
    have := (abs_le.1 ed').2
    have t : (1.51 : ℝ) / 2 ^ 53 * 2 + 2 / 2 ^ 400 ≤ 1 := by norm_num
    linarith only [this, hd2, t]
  obtain ⟨fD, vD⟩ := w_mul_exact A.fg fdh (by
    rw [abs_mul, g1, one_mul, abs_of_pos hdh0]
    have : val dh ≤ 3 * val b := by
      have := mul_le_mul_of_nonneg_right hdi2 hb.le
      rwa [mul_assoc, hib, mul_one] at this
    have h2 : (4 : ℝ) * 2 ^ 600 ≤ 2 ^ 1000 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [this, h2, A.b1, hb]) (by
    rcases hgr with h | h <;> rw [h]
    · rw [one_mul]; exact onGrid_val fdh
    · rw [neg_one_mul]; exact onGrid_neg (onGrid_val fdh))
  generalize g * dh = D at *
  obtain ⟨Di, hDi⟩ : ∃ Di, Di = val D * i := ⟨_, rfl⟩
  have eDi : Di = val g * (val dh * i) := by rw [hDi, vD]; ring
  have aDi : |Di| = val dh * i := by
    rw [eDi, abs_mul, g1, one_mul, abs_of_pos (by linarith only [hdi1])]
  have hDi0 : Di ≠ 0 := by rw [← abs_pos, aDi]; linarith only [hdi1]
  have hD0 : val D ≠ 0 := fun h => hDi0 (by rw [hDi, h, zero_mul])
  -- `R`
  obtain ⟨f1, v1⟩ := wOne64_spec
  have hRi : val (d64 wOne64) / val D * val b = 1 / Di := by
    rw [v1, hDi, hi]; field_simp
  have hRb : |1 / Di| ≤ 1 := by
    rw [abs_div, abs_one, aDi, div_le_one (by linarith only [hdi1])]; exact hdi1
  have hRu : |val (d64 wOne64) / val D| ≤ 2 ^ 600 := by
    have e : val (d64 wOne64) / val D = 1 / Di * i := by rw [v1, hDi]; field_simp
    rw [e, abs_mul, abs_of_pos hi0]
    have := mul_le_mul hRb hi1 hi0.le (by norm_num); linarith only [this]
  obtain ⟨fR, eR⟩ := w_div f1 fD hD0 (hRu.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have hRa : |val (d64 wOne64 / D)| ≤ 2 ^ 602 := by
    have h1 := abs_le_of_sub (weaken_η eR)
    have h2 : (2 : ℝ) ^ 602 = 4 * 2 ^ 600 := by rw [show 602 = 2 + 600 by norm_num, pow_add]; norm_num
    have h3 : (1 : ℝ) ≤ 2 ^ 600 := one_le_pow₀ (by norm_num)
    rw [h2]; linarith only [h1, h3, hRu]
  have eR' := eR.sc hb.le A.b1
  rw [hRi] at eR'
  rw [← hR] at fR hRa eR'
  -- `z`
  obtain ⟨N, hN⟩ : ∃ N, N = val nh * i := ⟨_, rfl⟩
  rw [← hN] at en
  have t400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 300 := by norm_num
  have hN2 : |N| ≤ 2 := by
    have := abs_le_of_sub en
    have t : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 := by norm_num
    linarith only [this, hn1, t400, t]
  have eNR : val nh * val R = N * (val R * val b) := by rw [hN]; linear_combination (-(val nh * val R)) * hib
  have hRb2 : |val R * val b| ≤ 2 := by
    have := abs_le_of_sub eR'
    have t : (1 : ℝ) / 9007199254740992 + 1 / 2 ^ 400 ≤ 1 := by norm_num
    linarith only [this, hRb, t]
  have hNR : |val nh * val R| ≤ 4 := by
    rw [eNR]; exact (pm hN2 hRb2).trans (by norm_num)
  obtain ⟨fz, ez⟩ := w_mul fnh fR (hNR.trans (le_trans (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 1000))))
  have ez0 := ez.sc (i := 1) (by norm_num) (one_le_pow₀ (by norm_num))
  rw [mul_one, mul_one, eNR, ← hz] at ez0
  rw [← hz] at fz
  have hzq : |val z - N / Di| ≤ 3 / 9007199254740992 * |N / Di| + 1 / 2 ^ 398 := by
    have e1 : N * (val R * val b) - N / Di = N * (val R * val b - 1 / Di) := by ring
    have k1 : |N * (val R * val b) - N / Di| ≤ 1 / 9007199254740992 * |N / Di| + 2 / 2 ^ 400 := by
      rw [e1, abs_mul]
      have k := mul_le_mul_of_nonneg_left eR' (abs_nonneg N)
      have e2 : |N| * |1 / Di| = |N / Di| := by rw [← abs_mul, mul_one_div]
      have k3 := mul_le_mul_of_nonneg_right hN2 (show (0 : ℝ) ≤ 1 / 2 ^ 400 by positivity)
      linarith only [k, e2, k3]
    have k2 := abs_le_of_sub k1
    have k3 := abs_sub_le (val z) (N * (val R * val b)) (N / Di)
    linarith only [ez0, k1, k2, k3, abs_nonneg (N / Di)]
  have hz0 : N = 0 → val z = 0 := fun h => by
    have fz' := fz
    rw [hz] at fz' ⊢
    rw [mul_val fz', eNR, h, zero_mul, roundAt_of_onGrid onGrid_zero]
  have hN0 : N = 0 ∨ 1 / 2 ^ 116 ≤ |N| := by
    rcases hn0 with h | h
    · left
      rw [hN, vnh, h, roundAt_of_onGrid onGrid_zero, zero_mul]
    · right
      have := abs_sub_abs_le_abs_sub n N
      rw [abs_sub_comm] at this
      have t : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 118 := by norm_num
      linarith only [this, en, h, t400, t]
  -- the remainder
  obtain ⟨fr, er⟩ := z2_rem1 S A.b0 fm fz fnh fD hN.symm hDi.symm (by rw [aDi]; exact hdi1)
    (by rw [aDi]; exact hdi2) hN2 hz0 (fun _ => hN0.imp id (le_trans (by norm_num))) hzq
  rw [← hr] at fr er
  have hquot := kc_quot (by rw [aDi]; exact hdi1) (by rw [aDi]; exact hdi2) hzq eR' er
  have eRr : val R * val b * (val r * i) = val R * val r := by linear_combination (val R * val r) * hib
  rw [eRr] at hquot
  have hhead := kc_head (g := val g) g1 hd1 en ed'
  rw [← eDi, ← eH] at hhead
  have aH : |val g * H| = |H| := by rw [abs_mul, g1, one_mul]
  have hNDi := abs_le_of_sub hhead
  rw [aH] at hNDi
  have hHa := abs_nonneg H
  have t395 : (1 : ℝ) / 2 ^ 395 ≤ 1 / 2 ^ 385 := by norm_num
  have t398 : (1 : ℝ) / 2 ^ 398 ≤ 1 / 2 ^ 385 := by norm_num
  have t390 : (1 : ℝ) / 2 ^ 390 ≤ 1 / 2 ^ 385 := by norm_num
  have hzH : |val z - val g * H| ≤ 6 / 2 ^ 53 * |H| + 1 / 2 ^ 380 := by
    have := abs_sub_le (val z) (N / Di) (val g * H)
    linarith only [this, hzq, hhead, hNDi, hHa, t395, t398]
  refine ⟨fz, fR, fr, hRa, ?_, hzH, ?_, fun _ => ?_⟩
  · have h1 : |val r * i| ≤ 18 := by
      have h2 := abs_le_of_sub er
      have h3 := abs_sub N (val z * Di)
      have h4 : |val z * Di| ≤ 1 * 3 := pm (by
        have h5 := abs_le_of_sub hzH
        have t : (6 : ℝ) / 2 ^ 53 * 0.0387 + 1 / 2 ^ 380 ≤ 1 / 2 := by norm_num
        rw [aH] at h5
        linarith only [h5, A.H0, t]) (by rw [aDi]; exact hdi2)
      have t : (2 : ℝ) / 2 ^ 74 + 1 / 2 ^ 396 ≤ 1 := by norm_num
      linarith only [h2, h3, h4, hN2, t]
    have e : val r = val r * i * val b := by rw [mul_assoc, hib, mul_one]
    have h2 := pm h1 (show |val b| ≤ 2 ^ 600 by rw [abs_of_pos hb]; exact A.b1)
    rw [← e] at h2
    have h3 : (2 : ℝ) ^ 610 = 1024 * 2 ^ 600 := by rw [show 610 = 10 + 600 by norm_num, pow_add]; norm_num
    rw [h3]; linarith only [h2, A.b0, A.b1, hb]
  · have hκ0 : 0 ≤ κ := by linarith only [A.κ0]
    have hκ1 := A.κ1
    have hκH := mul_nonneg hκ0 hHa
    have k385 : κ * (1 / 2 ^ 385) ≤ |F| / 2 ^ 80 := by
      have := mul_le_mul_of_nonneg_right hκ1 (show (0 : ℝ) ≤ 1 / 2 ^ 385 by positivity)
      have t : (1 : ℝ) / 2 ^ 385 ≤ 1 / 2 ^ 61 / 2 ^ 80 := by norm_num
      linarith only [this, t, hF61]
    rcases A.cases with ⟨c0, -, -, -, h1⟩ | ⟨h1, -⟩
    · -- exact operands
      obtain ⟨e1, e2⟩ := hzero c0
      have e3 : N / Di = val g * H := by
        rw [eDi, hN, e1, e2, A.eH, c0, zero_mul, zero_mul, sub_zero, zero_add, mul_comm (val b) i, hib]
        have hgg : val g * val g = 1 := by rw [← abs_mul_abs_self, g1, one_mul]
        rw [mul_one, div_eq_iff hg0, eQ]; linear_combination (-(val a * i)) * hgg
      rw [e3] at hquot
      rw [aH] at hquot
      have k := mul_le_mul_of_nonneg_left (hquot.trans (add_le_add le_rfl t390)) hκ0
      linarith only [k, h1, k385, hF61]
    · have k1 := abs_sub_le (val z + val R * val r) (N / Di) (val g * H)
      have k := mul_le_mul_of_nonneg_left (k1.trans (show _ ≤ 2.521 / 2 ^ 53 * |H| + 3 * (1 / 2 ^ 385) by
        linarith only [hquot, hhead, hNDi, hHa, t395, t390])) hκ0
      linarith only [k, h1, k385, hF61]
  · refine hN0.imp hz0 fun h => ?_
    have h1 := abs_sub_abs_le_abs_sub (N / Di) (val z)
    rw [abs_sub_comm] at h1
    have h2 : |N| / 3 ≤ |N / Di| := by
      rw [abs_div, aDi]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith only [hdi1]) hdi2
    have t : (1 : ℝ) / 2 ^ 398 ≤ 1 / 2 ^ 130 := by norm_num
    linarith only [h, h1, h2, hzq, t]

end Mathri.Atan2.Row
