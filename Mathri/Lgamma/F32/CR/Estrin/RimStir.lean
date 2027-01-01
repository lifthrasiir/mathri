/-
The far end of `mathri_lgammaf_cr` (`Mathri.Lgamma.rimS`), in every rounding mode: for `2^23 ≤ y < 2^121`
Stirling's series without its terms in `1/y`, with `log y = k·log 2 - M`, lies within `16·2^-52·log Γ(y)` of
`log Γ(y)` (`rimS_spec`), the margin of `Mathri.TMD.lgammaf_cell` there.
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.RimFn
import Mathri.Lgamma.F32.StirTail
import Mathri.Lgamma.F32.CR.Estrin.Log
import Mathri.Real.Stirling
import Mathri.Real.Log2Pi
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem half_spec : Fin64 (f64w wHalf64) ∧ val (f64w wHalf64) = 1 / 2 := by
  obtain ⟨f, e⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [e]; norm_num⟩
private theorem c0_spec : Fin64 (f64w wC0) ∧
    val (f64w wC0) = (7546925688126825 / 18014398509481984 : ℚ) := of_decodes (by decide +kernel)

private theorem c0_err : |val (f64w wC0) - (Real.log (2 * Real.pi) - 1) / 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.log_two_pi_mem
  rw [c0_spec.2]
  push_cast
  rw [abs_le]; constructor <;> linarith only [h2, h1]

/-- The terms left out. -/
private theorem rest_le {y : ℝ} (hy : 2 ^ 23 ≤ y) :
    |Mathri.Real.stirCorr y + Mathri.Real.stirE y| ≤ 101 / 100 / (12 * y) := by
  have hy0 : 0 < y := by linarith only [hy]
  have hE := Mathri.Real.abs_stirE_le hy0
  have hT0 : 0 < 1 / y := by positivity
  have hT1 : 1 / y ≤ 1 / 2 ^ 23 := one_div_le_one_div_of_le (by norm_num) hy
  set T := 1 / y with hT
  have hT1' : T ≤ 1 := hT1.trans (by norm_num)
  have t2 : T ^ 2 ≤ 1 / 2 ^ 23 := by
    have := pow_le_pow_of_le_one hT0.le hT1' (show 1 ≤ 2 by norm_num); rw [pow_one] at this
    exact this.trans hT1
  have t4 : T ^ 4 ≤ 1 / 2 ^ 23 := by
    have := pow_le_pow_of_le_one hT0.le hT1' (show 1 ≤ 4 by norm_num); rw [pow_one] at this
    exact this.trans hT1
  have t6 : T ^ 6 ≤ 1 / 2 ^ 23 := by
    have := pow_le_pow_of_le_one hT0.le hT1' (show 1 ≤ 6 by norm_num); rw [pow_one] at this
    exact this.trans hT1
  have p2 : 0 ≤ T ^ 2 := by positivity
  have p4 : 0 ≤ T ^ 4 := by positivity
  have p6 : 0 ≤ T ^ 6 := by positivity
  have hD : Mathri.Real.stirD ≤ 1 := by
    unfold Mathri.Real.stirD
    have hpi : (6 : ℝ) ^ 8 ≤ (2 * Real.pi) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.pi_gt_three]) 8
    rw [div_le_one (by positivity)]
    refine le_trans ?_ hpi
    norm_num [Nat.factorial]
  have hE' : |Mathri.Real.stirE y| ≤ T * (1 / 2 ^ 23) := by
    refine hE.trans ?_
    have e : Mathri.Real.stirD / (7 * y ^ 7) = Mathri.Real.stirD * (T * (T ^ 6 / 7)) := by
      rw [hT]; field_simp
    rw [e]
    have h7 : T * (T ^ 6 / 7) ≤ T * (1 / 2 ^ 23) := mul_le_mul_of_nonneg_left (by linarith only [t6, p6]) hT0.le
    have h8 : 0 ≤ T * (T ^ 6 / 7) := by positivity
    exact (mul_le_mul_of_nonneg_right hD h8).trans (by rw [one_mul]; exact h7)
  have hC : Mathri.Real.stirCorr y = T * (1 / 12 - T ^ 2 / 360 + T ^ 4 / 1260 - T ^ 6 / 1680) := corr_eq hy0.ne'
  have hC' : |Mathri.Real.stirCorr y| ≤ T * (1 / 12 + 1 / 2 ^ 23) := by
    rw [hC, abs_mul, abs_of_pos hT0]
    refine mul_le_mul_of_nonneg_left ?_ hT0.le
    rw [abs_le]; constructor <;> linarith only [t2, t4, t6, p2, p4, p6]
  refine (abs_add_le _ _).trans ((add_le_add hC' hE').trans ?_)
  have e : 101 / 100 / (12 * y) = T * (101 / 1200) := by rw [hT]; field_simp; norm_num
  rw [e, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by norm_num) hT0.le

/-- The products and the last sum, `a = y - 1/2` and `b = log y - 1`. -/
private theorem far_real {a b h t p c0 C R S r s : ℝ} (ha : 2 ^ 22 ≤ a) (hb : 149 / 10 ≤ b)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 2) (hrs : r + s ≤ 1345 / 100)
    (hh : |h - a| ≤ s / 2 ^ 52 * a) (ht : |t - b| ≤ r / 2 ^ 52 * b)
    (hp : |p - h * t| ≤ 1 / 2 ^ 52 * |h * t| + 1 / 2 ^ 1000)
    (hS : |S - (p + c0)| ≤ 1 / 2 ^ 52 * |p + c0| + 1 / 2 ^ 1000)
    (hc : |c0 - C| ≤ 1 / 2 ^ 55) (hC : 41 / 100 ≤ C ∧ C ≤ 42 / 100) (hR : |R| ≤ 37 / 100 / 2 ^ 52 * (a * b)) :
    |S - (a * b + C + R)| ≤ 16 / 2 ^ 52 * (a * b + C + R) := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hb0 : 0 ≤ b := by linarith only [hb]
  set P := a * b with hP
  have hP1 : 2 ^ 22 * (149 / 10) ≤ P := mul_le_mul ha hb (by norm_num) ha0
  have hr1 : r ≤ 1345 / 100 := by linarith only [hrs, hs0]
  have hD : |h * t - P| ≤ (1345 / 100 + 1 / 1000) / 2 ^ 52 * P := by
    have e : h * t - P = (h - a) * b + a * (t - b) + (h - a) * (t - b) := by rw [hP]; ring
    have m1 : |(h - a) * b| ≤ s / 2 ^ 52 * P := by
      rw [abs_mul, abs_of_nonneg hb0, hP, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hb0
    have m2 : |a * (t - b)| ≤ r / 2 ^ 52 * P := by
      rw [abs_mul, abs_of_nonneg ha0]
      exact (mul_le_mul_of_nonneg_left ht ha0).trans (by rw [hP]; exact le_of_eq (by ring))
    have m3 : |(h - a) * (t - b)| ≤ 1 / 1000 / 2 ^ 52 * P := by
      rw [abs_mul]
      have q1 : |h - a| ≤ 2 / 2 ^ 52 * a := hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hs1]) ha0)
      have q2 : |t - b| ≤ 14 / 2 ^ 52 * b := ht.trans (mul_le_mul_of_nonneg_right (by linarith only [hr1]) hb0)
      refine (mul_le_mul q1 q2 (abs_nonneg _) (by positivity)).trans ?_
      have e2 : 2 / 2 ^ 52 * a * (14 / 2 ^ 52 * b) = 28 / 2 ^ 104 * P := by rw [hP]; ring
      rw [e2]; exact mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hP1])
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have e3 : (1345 / 100 + 1 / 1000) / 2 ^ 52 * P =
      (1345 / 100 - (r + s)) / 2 ^ 52 * P + (s / 2 ^ 52 * P + r / 2 ^ 52 * P + 1 / 1000 / 2 ^ 52 * P) := by ring
    have h9 : 0 ≤ (1345 / 100 - (r + s)) / 2 ^ 52 * P :=
      mul_nonneg (div_nonneg (by linarith only [hrs]) (by positivity)) (by linarith only [hP1])
    linarith only [m1, m2, m3, e3, h9]
  clear_value P
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  have hht : |h * t| ≤ P * (1 + 1 / 2 ^ 48) := by rw [abs_le]; constructor <;> linarith only [d1, d2, hP1]
  have hp1 := mul_le_mul_of_nonneg_left hht (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  have hpc : |p + c0| ≤ P * (1 + 1 / 2 ^ 47) + 1 := by
    rw [abs_le]; constructor <;> linarith only [p1, p2, hp1, d1, d2, c1, c2, hC.1, hC.2, hP1]
  have hs1 := mul_le_mul_of_nonneg_left hpc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  rw [abs_le]; constructor <;>
    linarith only [s1, s2, hs1, p1, p2, hp1, d1, d2, c1, c2, r1, r2, hC.1, hC.2, hP1]

/-- **The far end**: `M` is `-log (y·2^-k)` and `c` is `k·log 2`, `k = 64` or `128`, `s = 0` where
`y - 1/2` is exact. -/
theorem rimS_spec (m : IR.Mode) {y c M : Binary64} (fy : Fin64 y) (fc : Fin64 c) (fM : Fin64 M)
    (h0 : 2 ^ 23 ≤ val y) (h1 : val y ≤ 2 ^ 121) {K q s : ℝ}
    (hK : 0 ≤ K - Real.log (val y)) (hK1 : K ≤ 89) (hq : q ≤ 16) (hs0 : 0 ≤ s) (hs1 : s ≤ 2)
    (hc : |val c - K| ≤ q / 2 ^ 52)
    (hM : |val M - (K - Real.log (val y))| ≤ (11 / 2 * (K - Real.log (val y)) + 4) / 2 ^ 52)
    (hh : |val (sub64M m y (f64w wHalf64)) - (val y - 1 / 2)| ≤ s / 2 ^ 52 * (val y - 1 / 2))
    (hr : 11 / 2 * (K - Real.log (val y)) + 4 + q + 2 * Real.log (val y) + 1 / 100 +
      s * (Real.log (val y) - 1) ≤ 1345 / 100 * (Real.log (val y) - 1)) :
    Fin64 (rimS m y c M) ∧ |val (rimS m y c M) - Real.log (Real.Gamma (val y))| ≤
      16 / 2 ^ 52 * Real.log (Real.Gamma (val y)) ∧ |val (rimS m y c M)| ≤ 2 ^ 121 * 100 := by
  have h2u : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h2η : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have hy0 : 0 < val y := by linarith only [h0]
  set L := Real.log (val y) with hLd
  have hL1 : 159 / 10 ≤ L := by
    have h := Real.log_le_log (by norm_num) h0
    rw [Real.log_pow] at h; push_cast at h
    linarith only [h, Real.log_two_gt_d9]
  have big : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨m1, m2⟩ := abs_le.1 hM
  have eL : |val c - val M - L| ≤ (11 / 2 * (K - L) + 4 + q) / 2 ^ 52 := by
    have e : (11 / 2 * (K - L) + 4 + q) / 2 ^ 52 = (11 / 2 * (K - L) + 4) / 2 ^ 52 + q / 2 ^ 52 := by ring
    rw [e, abs_le]; constructor <;> linarith only [c1, c2, m1, m2]
  have sm : (11 / 2 * (K - L) + 4 + q) / 2 ^ 52 ≤ 1 / 2 ^ 42 := by
    rw [div_le_iff₀ (by norm_num)]
    have : (1 : ℝ) / 2 ^ 42 * 2 ^ 52 = 1024 := by norm_num
    rw [this]; linarith only [hK1, hL1, hq]
  obtain ⟨l1, l2⟩ := abs_le.1 eL
  have cm : |val c - val M| ≤ L + 1 / 2 ^ 42 := by rw [abs_le]; constructor <;> linarith only [l1, l2, sm, hL1]
  have hL89 : L ≤ 89 := by linarith only [hK, hK1]
  obtain ⟨f1, e1⟩ := subM_err m fc fM (cm.trans ((by linarith only [hL89] : _ ≤ (2 : ℝ) ^ 200).trans big))
  rw [h2u] at e1
  set t1 := sub64M m c M with ht1
  have e1' : |val t1 - (val c - val M)| ≤ 1 / 2 ^ 52 * (L + 1 / 2 ^ 42) + 1 / 2 ^ 1000 :=
    e1.trans (add_le_add (mul_le_mul_of_nonneg_left cm (by norm_num)) h2η)
  obtain ⟨a1, a2⟩ := abs_le.1 e1'
  have t1b : |val t1 - val (f64w wLOne)| ≤ L := by
    rw [wLOne_spec.2, abs_le]; constructor <;> linarith only [a1, a2, l1, l2, sm, hL1, hL89]
  obtain ⟨f2, e2⟩ := subM_err m f1 wLOne_spec.1 (t1b.trans ((by linarith only [hL89] : _ ≤ (2 : ℝ) ^ 200).trans big))
  rw [h2u] at e2
  have e2' := e2.trans (add_le_add (mul_le_mul_of_nonneg_left t1b (by norm_num)) h2η)
  rw [wLOne_spec.2] at e2'
  set t2 := sub64M m t1 (f64w wLOne) with ht2
  obtain ⟨b1, b2⟩ := abs_le.1 e2'
  have et : |val t2 - (L - 1)| ≤ (1345 / 100 - s) / 2 ^ 52 * (L - 1) := by
    have e3 : (11 / 2 * (K - L) + 4 + q) / 2 ^ 52 + 2 * L / 2 ^ 52 + 1 / 100 / 2 ^ 52 ≤
        (1345 / 100 - s) / 2 ^ 52 * (L - 1) := by
      have := div_le_div_of_nonneg_right hr (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
      have e4 : (11 / 2 * (K - L) + 4 + q) / 2 ^ 52 + 2 * L / 2 ^ 52 + 1 / 100 / 2 ^ 52 =
        (11 / 2 * (K - L) + 4 + q + 2 * L + 1 / 100 + s * (L - 1)) / 2 ^ 52 - s * (L - 1) / 2 ^ 52 := by ring
      have e5 : (1345 / 100 - s) / 2 ^ 52 * (L - 1) = 1345 / 100 * (L - 1) / 2 ^ 52 - s * (L - 1) / 2 ^ 52 := by ring
      rw [e4, e5]; linarith only [this]
    have h9 : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 42) + 2 / 2 ^ 1000 ≤ 1 / 100 / 2 ^ 52 := by norm_num
    refine le_trans ?_ e3
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, l1, l2, h9]
  have t2b : |val t2| ≤ 90 := by
    rw [wLOne_spec.2] at t1b
    obtain ⟨g1, g2⟩ := abs_le.1 t1b
    rw [abs_le]; constructor <;> linarith only [b1, b2, g1, g2, hL89]
  have hhr : |val y - val (f64w wHalf64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [half_spec.2]
    refine le_trans ?_ big
    have : (2 : ℝ) ^ 121 ≤ 2 ^ 200 := by norm_num
    rw [abs_le]; constructor <;> linarith only [h0, h1, this]
  obtain ⟨f3, -⟩ := subM_err m fy half_spec.1 hhr
  set h := sub64M m y (f64w wHalf64) with hhd
  have hb' : |val h| ≤ 2 ^ 122 := by
    obtain ⟨g1, g2⟩ := abs_le.1 hh
    have g3 : s / 2 ^ 52 * (val y - 1 / 2) ≤ 2 / 2 ^ 52 * (val y - 1 / 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs1 (by norm_num)) (by linarith only [h0])
    rw [abs_le]; constructor <;> linarith only [g1, g2, g3, h0, h1]
  have hpb : |val h * val t2| ≤ 2 ^ 122 * 90 := by
    rw [abs_mul]; exact mul_le_mul hb' t2b (abs_nonneg _) (by norm_num)
  obtain ⟨f4, e4⟩ := mulM_err m f3 f2 (hpb.trans ((by norm_num : (2 : ℝ) ^ 122 * 90 ≤ 2 ^ 200).trans big))
  rw [h2u] at e4
  set p := mul64M m h t2 with hpd
  have hpb' : |val p| ≤ 2 ^ 130 := by
    have g1 := abs_sub_abs_le_abs_sub (val p) (val h * val t2)
    have g2 := mul_le_mul_of_nonneg_left hpb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have g3 : (1 : ℝ) / 2 ^ 52 * (2 ^ 122 * 90) + 1 / 2 ^ 1000 + 2 ^ 122 * 90 ≤ 2 ^ 130 := by norm_num
    linarith only [g1, g2, g3, e4, h2η, hpb]
  have hc0v : |val (f64w wC0)| ≤ 1 := by rw [c0_spec.2]; norm_num [abs_le]
  obtain ⟨f5, e5⟩ := addM_err m f4 c0_spec.1 ((abs_add_le _ _).trans
    ((by have : (2 : ℝ) ^ 130 + 1 ≤ 2 ^ 200 := by norm_num
         linarith only [this, hpb', hc0v] : _ ≤ (2 : ℝ) ^ 200).trans big))
  rw [h2u] at e5
  have hL2 : 1594 / 100 ≤ L := by
    have h := Real.log_le_log (by norm_num) h0
    rw [Real.log_pow] at h; push_cast at h
    linarith only [h, Real.log_two_gt_d9]
  have hL3 : L ≤ 84 := by
    have h := Real.log_le_log hy0 h1
    rw [Real.log_pow] at h; push_cast at h
    linarith only [h, Real.log_two_lt_d9]
  have hCm : 41 / 100 ≤ (Real.log (2 * Real.pi) - 1) / 2 ∧ (Real.log (2 * Real.pi) - 1) / 2 ≤ 42 / 100 := by
    obtain ⟨g1, g2⟩ := Mathri.Real.log_two_pi_mem
    constructor <;> linarith only [g1, g2]
  set a := val y - 1 / 2 with had
  have ha : 2 ^ 23 - 1 / 2 ≤ a := by linarith only [h0, had]
  have hR : |Mathri.Real.stirCorr (val y) + Mathri.Real.stirE (val y)| ≤ 37 / 100 / 2 ^ 52 * (a * (L - 1)) := by
    refine (rest_le h0).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have g1 : (2 ^ 23 - 1 / 2) * (1494 / 100) ≤ a * (L - 1) :=
      mul_le_mul ha (by linarith only [hL2]) (by norm_num) (by linarith only [ha])
    have g2 := mul_le_mul g1 h0 (by norm_num) ((by norm_num : (0 : ℝ) ≤ (2 ^ 23 - 1 / 2) * (1494 / 100)).trans g1)
    have e6 : 37 / 100 / 2 ^ 52 * (a * (L - 1)) * (12 * val y) = 444 / 100 / 2 ^ 52 * (a * (L - 1) * val y) := by ring
    rw [e6]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g2 (by norm_num))
    norm_num
  have hG : Real.log (Real.Gamma (val y)) = a * (L - 1) + (Real.log (2 * Real.pi) - 1) / 2 +
      (Mathri.Real.stirCorr (val y) + Mathri.Real.stirE (val y)) := by
    unfold Mathri.Real.stirE Mathri.Real.stirMain
    rw [← hLd, had]; ring
  have key := far_real (r := 1345 / 100 - s) (s := s) (S := val (rimS m y c M)) (by linarith only [ha])
    (by linarith only [hL2]) hs0 hs1 (sub_add_cancel _ _).le hh et (e4.trans (add_le_add le_rfl h2η))
    (e5.trans (add_le_add le_rfl h2η)) c0_err hCm hR
  rw [← hG] at key
  refine ⟨f5, key, ?_⟩
  have hab : a * (L - 1) ≤ 2 ^ 121 * 83 :=
    mul_le_mul (by linarith only [h1, had]) (by linarith only [hL3]) (by linarith only [hL2]) (by norm_num)
  have hab0 : 0 ≤ a * (L - 1) := mul_nonneg (by linarith only [ha]) (by linarith only [hL2])
  obtain ⟨g1, g2⟩ := abs_le.1 key
  obtain ⟨r1, r2⟩ := abs_le.1 hR
  rw [hG] at g1 g2
  rw [abs_le]; constructor <;> linarith only [g1, g2, r1, r2, hab, hab0, hCm.1, hCm.2]

end Mathri.Lgamma
