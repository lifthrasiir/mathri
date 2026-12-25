/-
The kernels of the binary32 `expint_e1` (`Mathri.Special.ExpintE1.valF`) against `E₁`, in round-to-nearest, for
any binary64 `log` within 2 ulp: `near_spec` below `4`, `large_spec` from there on, both within
`2^-26·E₁(x)`.
-/
module

public import Mathri.Special.ExpintE1.F32.P0.Cert
public import Mathri.Log.Spec
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F32.Grid
import Mathri.F32.Directed
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.ExpintE1

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp10m1 (hornerM hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv decodes_dq)
open Mathri.Special.Erfcx (pvL)
open Mathri.Special.Dawson (pvQ pvQ_cast)
open Mathri.Special.Shi (farM far_err)
open Mathri.Special.ExpintE1.F32.P0.Data (P Q wG)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

private theorem exp1_le : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith only [this]
private theorem exp1_ge : (2.7 : ℝ) ≤ Real.exp 1 := by
  have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]

/-- `e^(-n) ≤ 2.7^-n`. -/
theorem exp_neg_le (n : ℕ) : Real.exp (-n) ≤ 1 / 2.7 ^ n := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  have := pow_le_pow_left₀ (by norm_num) exp1_ge n
  rwa [← Real.exp_nat_mul, mul_one] at this

/-! ## On the reals -/

/-- The constant. -/
private theorem const32 :
    |expintE1R 32 + Real.log 32 - ein 160 32 - dq wG| ≤ 1 / 2 ^ 38 := by
  obtain ⟨-, -, g1, g2⟩ := G_ok
  obtain ⟨c1, c2⟩ := (Enclosure.converges_log (by norm_num : (0 : ℚ) < 2)).contains 80
  have g1' := (Rat.cast_le (K := ℝ)).2 g1
  have g2' := (Rat.cast_le (K := ℝ)).2 g2
  push_cast at g1' g2' c1 c2
  have e : ein 160 32 = (ser32 : ℝ) := by
    unfold ein ser32
    rw [pvQ_cast, pv_map_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have hl : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h1 := expintE1R_le (x := 32) (by norm_num)
  have h2 := expintE1R_nonneg (x := 32) (by norm_num)
  have h3 := exp_neg_le 32
  have h4 : (1 : ℝ) / 2.7 ^ 32 ≤ 1 / 2 ^ 40 := by norm_num
  have h5 := h3.trans h4
  push_cast at h5
  rw [e, hl, abs_le]
  constructor <;> linarith only [g1', g2', c1, c2, h1, h2, h5]

/-- **Below `4`.** -/
theorem near_real {x : ℝ} (h0 : 0 < x) (hx : x ≤ 4) :
    |dq wG + x * pv serT (x / 8) - Real.log x - expintE1R x| ≤ 1 / 2 ^ 37 := by
  have hε : (32 : ℝ) ^ 160 / (160 + 1).factorial * Real.exp 32 ≤ 1 / 2 ^ 60 := by
    have h : Real.exp 32 ≤ 3 ^ 32 := by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le exp1_le 32
      rwa [← Real.exp_nat_mul, mul_one] at this
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h := abs_series_sub_le hε h0 (by linarith only [hx])
  have e : ein 160 x = x * pv serT (x / 8) := by
    unfold ein serT
    rw [pv_map_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    have : (8 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_pow, pow_succ]; field_simp
  rw [e] at h
  obtain ⟨a1, a2⟩ := abs_le.1 h
  obtain ⟨b1, b2⟩ := abs_le.1 const32
  have hs : (1 : ℝ) / 2 ^ 60 * (32 - x) ≤ 1 / 2 ^ 38 := by
    have : (1 : ℝ) / 2 ^ 60 * 32 ≤ 1 / 2 ^ 38 := by norm_num
    linarith only [this, h0]
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, hs]

/-- **`P` from `4` on.** -/
theorem P_spec {x : ℝ} (hx : 4 ≤ x) :
    |Real.exp (-x) * pv Pq (7 / 2 / x - 7 / 16) / x - expintE1R x| ≤
      1 / 2 ^ 30 * (Real.exp (-x) / x) := by
  have h := far_spec (p := Pq) (κ := 1 / 2 ^ 30) (by norm_num) (n := 64) P_res (by norm_num) P_abs hx
  push_cast at h; exact h

/-- `P ≥ 3/4`. -/
theorem P_ge {x : ℝ} (hx : 4 ≤ x) : 3 / 4 ≤ pv Pq (7 / 2 / x - 7 / 16) := by
  have ht0 : 0 < x := by linarith only [hx]
  have hw1 : 0 < 7 / 2 / x := by positivity
  have hw2 : 7 / 2 / x ≤ 7 / 8 := by rw [div_le_iff₀ ht0]; linarith only [hx]
  have hb := abs_pv_le_pbnd (padd Pq [-(7 / 8)]) (w := 7 / (8 * (8 : ℕ))) (by positivity) 8
    (-(7 / 16)) (s := 7 / 2 / x - 7 / 16) (by push_cast; linarith only [hw1])
    (by push_cast; linarith only [hw2])
  have hr := (Rat.cast_le (K := ℝ)).2 P_low
  have h := (abs_le.1 (hb.trans hr)).1
  rw [pv_padd] at h
  simp only [pv_cons, pv_nil] at h
  push_cast at h
  linarith only [h]

/-- `E₁(x) ≥ e^(-x)/(2x)` from `4` on. -/
theorem e1_ge {x : ℝ} (hx : 4 ≤ x) : 1 / 2 * (Real.exp (-x) / x) ≤ expintE1R x := by
  have ht0 : 0 < x := by linarith only [hx]
  have h1 := (abs_le.1 (P_spec hx)).2
  have hXa : 0 < Real.exp (-x) / x := div_pos (Real.exp_pos _) ht0
  have h3 := mul_le_mul_of_nonneg_left (P_ge hx) hXa.le
  rw [mul_div_right_comm] at h1
  have hs := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 1 / 4) hXa.le
  linarith only [h1, h3, hs]

theorem expintE1R_pos {x : ℝ} (hx : 0 < x) : 0 < expintE1R x := by
  have h4 : (4 : ℝ) ≤ max x 4 := le_max_right _ _
  have h := expintE1R_anti hx (le_max_left x 4)
  have h2 := e1_ge h4
  have : 0 < Real.exp (-(max x 4)) / max x 4 := div_pos (Real.exp_pos _) (by linarith only [h4])
  linarith only [h, h2, this]

private theorem e1_ge4 {x : ℝ} (h0 : 0 < x) (hx : x ≤ 4) : 1 / 2 ^ 10 ≤ expintE1R x := by
  refine le_trans ?_ (expintE1R_anti h0 hx)
  refine le_trans ?_ (e1_ge le_rfl)
  have h : Real.exp 4 ≤ 3 ^ 4 := by
    have := pow_le_pow_left₀ (Real.exp_pos 1).le exp1_le 4
    rwa [← Real.exp_nat_mul, mul_one] at this
  have h2 : ((3 : ℝ) ^ 4)⁻¹ ≤ Real.exp (-4) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 4) h
  have : (1 : ℝ) / 2 ^ 10 ≤ 1 / 2 * ((3 ^ 4)⁻¹ / 4) := by norm_num
  linarith only [this, h2]

/-! ## The kernels -/

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]
private theorem hη : 2 * η ≤ 1 / 2 ^ 700 := by norm_num [η]

/-- The `log` of a binary32. -/
private theorem log_err {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {z : Binary64}
    (zf : Fin64 z) (h0 : 1 / 2 ^ 149 ≤ val z) (h4 : val z ≤ 4) :
    Fin64 (L z) ∧ |val (L z) - Real.log (val z)| ≤ 1 / 2 ^ 44 ∧ |Real.log (val z)| ≤ 120 := by
  have hz : 0 < val z := lt_of_lt_of_le (by positivity) h0
  obtain ⟨f, e⟩ := hL.1 z zf hz
  have hb : |Real.log (val z)| ≤ 120 := by
    have l2 : Real.log 2 ≤ 7 / 10 := by
      have := Real.log_two_lt_d9; norm_num at this ⊢; linarith only [this]
    have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have a1 := Real.log_le_log (by positivity) h0
    have a2 := Real.log_le_log hz h4
    rw [one_div, Real.log_inv, Real.log_pow] at a1
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at a2
    push_cast at a1 a2
    rw [abs_le]; constructor <;> linarith only [a1, a2, l2, l0]
  refine ⟨f, e.trans ?_, hb⟩
  by_cases hv : Real.log (val z) = 0
  · rw [hv]
    have h := F64.ulp_le_of_lt (v := 1) (E := 1) (by norm_num) (by norm_num) (by norm_num)
    have h1 : F64.ulp 0 ≤ 1 / 2 ^ 52 := by
      have : F64.ulp 0 = 1 / 2 ^ 1074 := by
        unfold F64.ulp
        rw [Formats.BinaryInterchange.Model.ulpAt_zero, fmt_minSub, bpow_two]; norm_num
      rw [this]; norm_num
    norm_num at h1 ⊢; linarith only [h1]
  · have h := F64.ulp_le_of_lt (E := 7) hv (by norm_num)
      (by have : (2 : ℝ) ^ (7 : ℤ) = 128 := by norm_num
          rw [this]; linarith only [hb])
    have h2 : (2 : ℝ) ^ ((7 : ℤ) - 53) = 1 / 2 ^ 46 := by norm_num
    rw [h2] at h
    norm_num at h ⊢; linarith only [h]

/-- **Below `4`.** -/
theorem near_spec {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {a : Binary32}
    (ha : F32.Fin32 a) (hp : 0 < F32.val a) (h4 : F32.val a ≤ 4) :
    Fin64 (nearM L (extM .nearest a)) ∧
      |val (nearM L (extM .nearest a)) - expintE1R (F32.val a)| ≤
        1 / 2 ^ 26 * expintE1R (F32.val a) := by
  obtain ⟨zf, zv⟩ := extM_spec .nearest ha
  have hmin : 1 / 2 ^ 149 ≤ F32.val a := by
    have := F32.min_le_abs_val ha hp.ne'
    rw [abs_of_pos hp] at this
    refine le_trans (le_of_eq ?_) this
    rw [zpow_neg, one_div]; norm_cast
  obtain ⟨Lf, Le, Lb⟩ := log_err hL zf (by rw [zv]; exact hmin) (by rw [zv]; exact h4)
  rw [zv] at Le Lb
  obtain ⟨cf, cv⟩ := of_decodes (w := wEighth) (q := 1 / 8) (by decide +kernel)
  obtain ⟨gf, gv⟩ := of_decodes (decodes_dq G_ok.1)
  have g1 : |(dq wG : ℝ)| ≤ 1 := by exact_mod_cast G_ok.2.1
  change Fin64 (f64w wEighth) at cf
  change val (f64w wEighth) = _ at cv
  change Fin64 (f64w wG) at gf
  change val (f64w wG) = _ at gv
  push_cast at cv
  have hr := near_real hp h4
  have hge := e1_ge4 hp h4
  unfold nearM
  set b := F32.val a
  have hη' : 2 * η ≤ 1 / 2 ^ 60 := hη.trans (by norm_num)
  -- w = a/8
  have eW : b * (1 / 8) = b / 8 := by ring
  have hW0 : 0 < b / 8 := by positivity
  have hW1 : b / 8 ≤ 1 / 2 := by linarith only [h4]
  obtain ⟨wf, we⟩ := mulM_exact (m := .nearest) zf cf
    (by rw [zv, cv, eW, abs_of_pos hW0, h1023]; exact hW1.trans (by norm_num))
    (by rw [zv, cv, eW]
        obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val ha
        have : b / 8 = (mm : ℝ) * 2 ^ (ee - 3) := by
          rw [show b = _ from he, zpow_sub₀ (by norm_num)]; norm_num; ring
        rw [this]
        exact onGrid_of_int _ _ (by omega) (by omega))
  rw [zv, cv, eW] at we
  change Fin64 (mul64M .nearest (extM .nearest a) (f64w wEighth)) at wf
  change val (mul64M .nearest (extM .nearest a) (f64w wEighth)) = _ at we
  set w := mul64M .nearest (extM .nearest a) (f64w wEighth)
  have hWR : |b / 8| ≤ ((1 / 2 : ℚ) : ℝ) := by rw [abs_of_pos hW0]; push_cast; exact hW1
  -- H
  obtain ⟨Q1, Q2, Q3, -, Q5, Q6⟩ := Q_ok
  obtain ⟨Hf, He⟩ := Erf.hornerM_HornerErr .nearest (R := 1 / 2) (by norm_num) (by norm_num) wf
    (by rw [we]; exact hWR) (forall₂_dq Q1)
    (fun c hc => of_decide_eq_true (List.all_eq_true.1 Q2 c hc)) (by decide)
  rw [hornerR_eq_pv, we] at He
  have Q3' := (Rat.cast_le (K := ℝ)).2 Q3
  have Q5' := (Rat.cast_le (K := ℝ)).2 Q5
  have Q6' := (Rat.cast_le (K := ℝ)).2 Q6
  push_cast at Q3' Q5' Q6'
  have hG := (abs_pv_le hWR (Q.map dq)).trans Q5'
  have hD := (abs_pv_le hWR (padd (Q.map dq) (psmul (-1) serT))).trans Q6'
  rw [pv_padd, pv_psmul, Rat.cast_neg, Rat.cast_one] at hD
  set p := pv (Q.map dq) (b / 8)
  set q := pv serT (b / 8)
  set H := hornerM .nearest w Q
  have hH : |val H - q| ≤ 1 / 2 ^ 40 := by
    have h1 := He.trans Q3'
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 hD
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]
  have hHb : |val H| ≤ 17 := by
    have h1 := He.trans Q3'
    have := abs_sub_abs_le_abs_sub (val H) p
    have hs : (1 : ℝ) / 2 ^ 45 ≤ 1 := by norm_num
    linarith only [this, h1, hG, hs]
  -- t = a·H
  have hbH : |b * val H| ≤ 4 * 17 := by
    rw [abs_mul, abs_of_pos hp]; exact mul_le_mul h4 hHb (abs_nonneg _) (by norm_num)
  obtain ⟨tf, te⟩ := mulM_err (m := .nearest) zf Hf
    (by rw [zv, h1023]; exact hbH.trans (by norm_num))
  rw [zv, hu] at te
  change Fin64 (mul64M .nearest (extM .nearest a) H) at tf
  change |val (mul64M .nearest (extM .nearest a) H) - _| ≤ _ at te
  set t := mul64M .nearest (extM .nearest a) H
  have htb : |val t - b * val H| ≤ 1 / 2 ^ 45 := by linarith only [te, hbH, hη']
  have hbq : |b * val H - b * q| ≤ 4 * (1 / 2 ^ 40) := by
    rw [← mul_sub, abs_mul, abs_of_pos hp]; exact mul_le_mul h4 hH (abs_nonneg _) (by norm_num)
  have htB : |val t| ≤ 69 := by
    have := abs_sub_abs_le_abs_sub (val t) (b * val H)
    have hs : (1 : ℝ) / 2 ^ 45 ≤ 1 := by norm_num
    linarith only [this, htb, hbH, hs]
  -- s = Γ + t
  have hsb : |dq wG + val t| ≤ 70 := (abs_add_le _ _).trans (by linarith only [g1, htB])
  obtain ⟨sf, se⟩ := addM_err (m := .nearest) gf tf
    (by rw [show val (f64w wG) = _ from gv, h1023]; exact hsb.trans (by norm_num))
  rw [show val (f64w wG) = _ from gv, hu] at se
  change Fin64 (add64M .nearest (f64w wG) t) at sf
  change |val (add64M .nearest (f64w wG) t) - _| ≤ _ at se
  set s := add64M .nearest (f64w wG) t
  have hse : |val s - (dq wG + val t)| ≤ 1 / 2 ^ 45 := by linarith only [se, hsb, hη']
  -- y = s - l
  have hyb : |val s - val (L (extM .nearest a))| ≤ 200 := by
    have h1 := abs_sub_abs_le_abs_sub (val s) (dq wG + val t)
    have h2 := abs_sub_abs_le_abs_sub (val (L (extM .nearest a))) (Real.log b)
    have h3 := abs_sub (val s) (val (L (extM .nearest a)))
    have hs : (1 : ℝ) / 2 ^ 45 ≤ 1 := by norm_num
    have hs2 : (1 : ℝ) / 2 ^ 44 ≤ 1 := by norm_num
    linarith only [h1, h2, h3, hse, hsb, Le, Lb, hs, hs2]
  obtain ⟨yf, ye⟩ := subM_err (m := .nearest) sf Lf (hyb.trans (by rw [h1023]; norm_num))
  rw [hu] at ye
  refine ⟨yf, ?_⟩
  change |val (sub64M .nearest s (L (extM .nearest a))) - _| ≤ _ at ye
  have hye : |val (sub64M .nearest s (L (extM .nearest a))) - (val s - val (L (extM .nearest a)))| ≤
      1 / 2 ^ 44 := by linarith only [ye, hyb, hη']
  obtain ⟨a1, a2⟩ := abs_le.1 hye
  obtain ⟨b1, b2⟩ := abs_le.1 hse
  obtain ⟨c1, c2⟩ := abs_le.1 htb
  obtain ⟨d1, d2⟩ := abs_le.1 hbq
  obtain ⟨e1, e2⟩ := abs_le.1 Le
  obtain ⟨f1, f2⟩ := abs_le.1 hr
  have hfin : (1 : ℝ) / 2 ^ 44 + 1 / 2 ^ 45 + 1 / 2 ^ 45 + 4 * (1 / 2 ^ 40) + 1 / 2 ^ 44 + 1 / 2 ^ 37 ≤
      1 / 2 ^ 26 * (1 / 2 ^ 10) := by norm_num
  rw [abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, f1, f2, hfin, hge]

/-- `E₁ ≤ 2^120` on the binary32 in `(0, 4]`. -/
theorem e1_le {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a) (h4 : F32.val a ≤ 4) :
    expintE1R (F32.val a) ≤ 2 ^ 120 := by
  have hmin : 1 / 2 ^ 149 ≤ F32.val a := by
    have := F32.min_le_abs_val ha hp.ne'
    rw [abs_of_pos hp] at this
    refine le_trans (le_of_eq ?_) this
    rw [zpow_neg, one_div]; norm_cast
  have h1 := (abs_le.1 (near_real hp h4)).1
  have hW0 : 0 < F32.val a / 8 := by positivity
  have hWR : |F32.val a / 8| ≤ ((1 / 2 : ℚ) : ℝ) := by
    rw [abs_of_pos hW0]; push_cast; linarith only [h4]
  have hs : pabs serT (1 / 2) ≤ 32 := by decide +kernel
  have hs' := (abs_pv_le hWR serT).trans ((Rat.cast_le (K := ℝ)).2 hs)
  push_cast at hs'
  have h2 := mul_le_mul h4 hs' (abs_nonneg _) (by norm_num)
  have h3 := le_abs_self (F32.val a * pv serT (F32.val a / 8))
  rw [abs_mul, abs_of_pos hp] at h3
  have g1 : |(dq wG : ℝ)| ≤ 1 := by exact_mod_cast G_ok.2.1
  have h5 := Real.log_le_log (by positivity) hmin
  rw [one_div, Real.log_inv, Real.log_pow] at h5
  push_cast at h5
  have l2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith only [this]
  have hn : (1 : ℝ) + 4 * 32 + 149 + 1 / 2 ^ 37 ≤ 2 ^ 120 := by norm_num
  linarith only [h1, h2, h3, h5, l2, hn, (abs_le.1 g1).2]

private theorem qconst : dq wK = 7 / 2 ∧ dq wC = 7 / 16 := by decide +kernel

/-- **From `4` on.** -/
theorem large_spec {a : Binary32} (ha : F32.Fin32 a) (h4 : 4 ≤ F32.val a) (h128 : F32.val a ≤ 128) :
    let y := farM .nearest wK wC P (extM .nearest a) (Mathri.Exp.expE T512 .nearest (-extM .nearest a))
    Fin64 y ∧ |val y - expintE1R (F32.val a)| ≤ 1 / 2 ^ 26 * expintE1R (F32.val a) := by
  intro y
  obtain ⟨zf, zv⟩ := extM_spec .nearest ha
  set b := F32.val a
  have hb0 : 0 < b := by linarith only [h4]
  have nf := neg_fin zf
  have nv : val (-extM .nearest a) = -b := by rw [val_neg zf, zv]
  obtain ⟨Ef, Ee, -⟩ := Mathri.Exp.expE_spec tab512OK .nearest nf
    (by rw [nv, abs_neg, abs_of_pos hb0]; linarith only [h128])
  rw [nv] at Ee
  have hw1 : 0 < 7 / 2 / b := by positivity
  have hw2 : 7 / 2 / b ≤ 7 / 8 := by rw [div_le_iff₀ hb0]; linarith only [h4]
  have hX1 : 1 / 2 ^ 500 ≤ Real.exp (-b) := by
    have h : Real.exp 128 ≤ 3 ^ 128 := by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le exp1_le 128
      rwa [← Real.exp_nat_mul, mul_one] at this
    have h2 : ((3 : ℝ) ^ 128)⁻¹ ≤ Real.exp (-128) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) h
    refine le_trans (le_trans (by norm_num) h2) (Real.exp_le_exp.2 (by linarith only [h128]))
  have hX2 : Real.exp (-b) ≤ 2 ^ 500 :=
    (Real.exp_le_one_iff.2 (by linarith only [hb0])).trans (by norm_num)
  obtain ⟨q1, q2⟩ := qconst
  have q1' : (dq wK : ℝ) = 7 / 2 := by rw [q1]; norm_num
  have q2' : (dq wC : ℝ) = 7 / 16 := by rw [q2]; norm_num
  obtain ⟨yf, ye⟩ := far_err P_ok .nearest ha (by linarith only [h4]) (by linarith only [h128]) Ef
    hX1 hX2 Ee (by rw [q1', q2', abs_le]; constructor <;> linarith only [hw1, hw2])
  rw [q1', q2'] at ye
  refine ⟨yf, ?_⟩
  have h1 := P_spec h4
  have h2 := e1_ge h4
  have hXa : 0 < Real.exp (-b) / b := div_pos (Real.exp_pos _) hb0
  have h3 := abs_sub_le (val y) (Real.exp (-b) * pv Pq (7 / 2 / b - 7 / 16) / b) (expintE1R b)
  have ye' : |val y - Real.exp (-b) * pv Pq (7 / 2 / b - 7 / 16) / b| ≤
      1 / 2 ^ 44 * (Real.exp (-b) / b) := ye
  linarith only [h1, h2, h3, ye', hXa]

/-- **From `128` on**, `E₁ < 2^-150`. -/
theorem tail_real {x : ℝ} (hx : 128 ≤ x) : expintE1R x ≤ 1 / 2 ^ 149 := by
  have h0 : 0 < x := by linarith only [hx]
  refine (expintE1R_le h0).trans ((div_le_self (Real.exp_pos _).le (by linarith only [hx])).trans ?_)
  refine (Real.exp_le_exp.2 (by push_cast; linarith only [hx] : -x ≤ -((128 : ℕ) : ℝ))).trans ((exp_neg_le 128).trans ?_)
  norm_num

end Mathri.Special.ExpintE1
