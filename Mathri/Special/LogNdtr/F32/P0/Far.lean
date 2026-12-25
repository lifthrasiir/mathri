/-
The kernel of `mathri_log_ndtrf_p0` for `x ≤ -30` (`far_spec`), up to the last value in range.
-/
module

public import Mathri.Special.LogNdtr.F32.P0.Near
import Mathri.Erf.F32.Poly
import Mathri.F64.ModeDiv
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode
import FloatLib.Tactic.FloatDecide
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.F32 (inf32 ninf32 zero32)
open FloatLib.Floats.Formats.Flocq (bpow bpow_binaryRadix)

set_option exponentiation.threshold 2000

/-! ## Far below zero -/

/-- `|log Q| ≤ 70` for `Q` in `[2^-70, 1]`. -/
theorem log_mid {Q : ℝ} (h1 : 1 / 2 ^ 70 ≤ Q) (h2 : Q ≤ 1) : |Real.log Q| ≤ 70 := by
  have h0 : 0 < Q := lt_of_lt_of_le (by positivity) h1
  have h3 : Real.log Q ≤ 0 := Real.log_nonpos h0.le h2
  have h4 := Real.log_le_log (by positivity) h1
  rw [one_div, Real.log_inv, Real.log_pow] at h4
  have h5 := Real.log_two_lt_d9
  rw [abs_of_nonpos h3]
  push_cast at h4; norm_num at h5
  linarith only [h4, h5]

/-- The factor `1 - v·(1 - 3v)` of the expansion, for `v ≈ V = 1/a²`. -/
theorem far_g {v : Binary64} {V : ℝ} (vf : Fin64 v) (hv0 : 0 < V) (hv1 : V ≤ 1 / 900)
    (ve' : |val v - V| ≤ 1 / 2 ^ 55) :
    Fin64 (sub64M .nearest (f64w wOne)
      (mul64M .nearest v (sub64M .nearest (f64w wOne) (mul64M .nearest v (f64w wThree))))) ∧
    |val (sub64M .nearest (f64w wOne)
      (mul64M .nearest v (sub64M .nearest (f64w wOne) (mul64M .nearest v (f64w wThree))))) -
        farG V| ≤ 1 / 2 ^ 48 := by
  obtain ⟨onf, ov⟩ := cOne
  obtain ⟨tf, tv⟩ := cThree
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  obtain ⟨v1, v2⟩ := abs_le.1 ve'
  have hvb : |val v| ≤ 1 / 100 := by
    rw [abs_le]; constructor <;> linarith only [v1, v2, hv0, hv1]
  have big : ∀ q : ℝ, |q| ≤ 100 → |q| ≤ 2 ^ (1023 : ℤ) := fun q hq => by
    rw [h1023]; exact hq.trans (by norm_num)
  have hη' : 2 * η ≤ 1 / 2 ^ 100 := hη.trans (by norm_num)
  -- p = 3v
  obtain ⟨pf, pe⟩ := mulM_err (m := .nearest) vf tf (big _ (by
    rw [tv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hvb]))
  rw [tv, hu, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at pe
  set p := mul64M .nearest v (f64w wThree)
  have pe' : |val p - 3 * val v| ≤ 1 / 2 ^ 55 := by
    rw [mul_comm 3]; linarith only [pe, hvb, hη']
  obtain ⟨b1, b2⟩ := abs_le.1 hvb
  obtain ⟨p1, p2⟩ := abs_le.1 pe'
  -- r = 1 - p
  obtain ⟨rf, re⟩ := subM_err (m := .nearest) onf pf (big _ (by
    rw [ov, abs_le]; constructor <;> linarith only [p1, p2, b1, b2]))
  rw [ov, hu] at re
  set r := sub64M .nearest (f64w wOne) p
  have r0 : |1 - val p| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [p1, p2, b1, b2]
  have re' : |val r - (1 - 3 * val v)| ≤ 1 / 2 ^ 50 := by
    have h := abs_sub_le (val r) (1 - val p) (1 - 3 * val v)
    rw [show 1 - val p - (1 - 3 * val v) = -(val p - 3 * val v) by ring, abs_neg] at h
    linarith only [h, re, r0, pe', hη']
  obtain ⟨r1, r2⟩ := abs_le.1 re'
  have rb : |val r| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [r1, r2, b1, b2]
  -- k = v·r
  have vr : |val v * val r| ≤ 1 / 50 := by
    rw [abs_mul]; have := mul_le_mul hvb rb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨kf, ke⟩ := mulM_err (m := .nearest) vf rf (big _ (by linarith only [vr]))
  rw [hu] at ke
  set k := mul64M .nearest v r
  have ke' : |val k - val v * val r| ≤ 1 / 2 ^ 55 := by linarith only [ke, vr, hη']
  obtain ⟨k1, k2⟩ := abs_le.1 ke'
  obtain ⟨w1, w2⟩ := abs_le.1 vr
  -- g = 1 - k
  obtain ⟨gf, ge⟩ := subM_err (m := .nearest) onf kf (big _ (by
    rw [ov, abs_le]; constructor <;> linarith only [k1, k2, w1, w2]))
  rw [ov, hu] at ge
  set g := sub64M .nearest (f64w wOne) k
  have g0 : |1 - val k| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [k1, k2, w1, w2]
  have hG : |val g - farG V| ≤ 1 / 2 ^ 48 := by
    have e1 : |val v * val r - val v * (1 - 3 * val v)| ≤ 1 / 2 ^ 50 := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul hvb re' (abs_nonneg _) (by norm_num)
      linarith only [this]
    have e2 : |val v * (1 - 3 * val v) - V * (1 - 3 * V)| ≤ 1 / 2 ^ 54 := by
      rw [show val v * (1 - 3 * val v) - V * (1 - 3 * V) =
        (val v - V) * (1 - 3 * (val v + V)) by ring, abs_mul]
      have : |1 - 3 * (val v + V)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith only [b1, b2, hv0, hv1]
      have := mul_le_mul ve' this (abs_nonneg _) (by positivity)
      linarith only [this]
    have t1 := abs_sub_le (val g) (1 - val k) (farG V)
    have t2 : 1 - val k - farG V = -((val k - val v * val r) +
        (val v * val r - val v * (1 - 3 * val v)) +
        (val v * (1 - 3 * val v) - V * (1 - 3 * V))) := by unfold farG; ring
    have t3 := abs_add_le ((val k - val v * val r) + (val v * val r - val v * (1 - 3 * val v)))
      (val v * (1 - 3 * val v) - V * (1 - 3 * V))
    have t4 := abs_add_le (val k - val v * val r) (val v * val r - val v * (1 - 3 * val v))
    rw [t2, abs_neg] at t1
    linarith only [t1, t3, t4, e1, e2, ke', ge, g0, hη']
  exact ⟨gf, hG⟩

/-- **`x ≤ -30`**, up to the last value in range. -/
theorem far_spec {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {a : Binary32}
    (ha : F32.Fin32 a) (h30 : 30 ≤ F32.val a) (hhi : F32.val a ≤ 11863282 * 2 ^ 41) :
    NearF (farM L (extM .nearest a)) (logNdtrR (-F32.val a)) := by
  obtain ⟨zf, zv⟩ := extM_spec .nearest ha
  obtain ⟨onf, ov⟩ := cOne
  obtain ⟨hf, hv⟩ := cHalf
  obtain ⟨cf, ce⟩ := cC'
  have hfar := logNdtr_far h30
  set A := F32.val a with hA
  set z := extM .nearest a
  have hA0 : 0 < A := by linarith only [h30]
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have hA65 : A ≤ 2 ^ 65 := hhi.trans (by norm_num)
  have hs1 : 900 ≤ A * A := by nlinarith only [h30]
  have hs2 : A * A ≤ (11863282 * 2 ^ 41) * (11863282 * 2 ^ 41) := mul_le_mul hhi hhi hA0.le (by positivity)
  have hs3 : A * A ≤ 2 ^ 130 := hs2.trans (by norm_num)
  -- s = A², exactly
  obtain ⟨sf, sv⟩ := mulM_exact (m := .nearest) zf zf
    (by rw [zv, abs_of_pos (by positivity), h1023]; exact hs3.trans (by norm_num))
    (by
      rw [zv]
      obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val ha
      rw [← hA] at he
      rw [he]
      have e : (mm : ℝ) * 2 ^ ee * (mm * 2 ^ ee) = ((mm * mm : ℤ) : ℝ) * 2 ^ (ee + ee) := by
        rw [zpow_add₀ (by norm_num)]; push_cast; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [abs_mul]
      have h0 : 0 ≤ |mm| := abs_nonneg _
      have : |mm| * |mm| < 2 ^ 24 * 2 ^ 24 := by nlinarith only [hm, h0]
      omega)
  rw [zv] at sv
  have sv' : val (mul64M .nearest z z) = A * A := sv
  set s := mul64M .nearest z z
  -- v = 1/s
  have hv0 : 0 < 1 / (A * A) := by positivity
  have hv1 : 1 / (A * A) ≤ 1 / 900 := one_div_le_one_div_of_le (by norm_num) hs1
  obtain ⟨vf, ve⟩ := divM_err .nearest onf sf (by rw [sv']; positivity) (by
    rw [ov, sv', abs_of_pos hv0, h1023]; exact hv1.trans (by norm_num))
  rw [ov, sv', abs_of_pos hv0, hu] at ve
  have ve' : |val (div64M .nearest (f64w wOne) s) - 1 / (A * A)| ≤ 1 / 2 ^ 55 := by
    refine ve.trans ?_
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [hv1, hη, this]
  set v := div64M .nearest (f64w wOne) s
  set V := 1 / (A * A) with hV
  have big : ∀ q : ℝ, |q| ≤ 100 → |q| ≤ 2 ^ (1023 : ℤ) := fun q hq => by
    rw [h1023]; exact hq.trans (by norm_num)
  have hη' : 2 * η ≤ 1 / 2 ^ 100 := hη.trans (by norm_num)
  obtain ⟨gf, hG⟩ := far_g vf hv0 hv1 ve'
  set g := sub64M .nearest (f64w wOne)
    (mul64M .nearest v (sub64M .nearest (f64w wOne) (mul64M .nearest v (f64w wThree))))
  have hG1 : 9 / 10 ≤ farG V := by
    unfold farG; have := sq_nonneg V; linarith only [this, hv1]
  have hG2 : farG V ≤ 1 := by
    unfold farG; have := mul_nonneg hv0.le (by linarith only [hv1] : 0 ≤ 1 - 3 * V)
    rw [pow_two]; linarith only [this]
  -- c = C'/a
  set K := (√(2 * Real.pi))⁻¹ with hK
  have hr0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hK0 : 1 / 3 ≤ K := by
    rw [hK, one_div]
    refine inv_anti₀ hr0 ?_
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith only [this]
  have hK1 : K ≤ 1 := by
    rw [hK]; refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]; linarith only [Real.pi_gt_three]
  obtain ⟨c1, c2⟩ := abs_le.1 ce
  have hC0 : 1 / 4 ≤ val (f64w wC') := by linarith only [c1, hK0]
  have hC1 : val (f64w wC') ≤ 2 := by linarith only [c2, hK1]
  have hCa : 0 < val (f64w wC') / A := div_pos (by linarith only [hC0]) hA0
  have hCa1 : val (f64w wC') / A ≤ 1 := by rw [div_le_one hA0]; linarith only [hC1, h30]
  obtain ⟨df, de⟩ := divM_relErr .nearest cf zf (by rw [zv]; exact hA0.ne')
    (by rw [zv, abs_of_pos hCa]
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 / 2 ^ 65 := by
              rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
          _ ≤ _ := div_le_div₀ (by linarith only [hC0]) hC0 hA0 hA65)
    (big _ (by rw [zv, abs_of_pos hCa]; linarith only [hCa1]))
  rw [zv, abs_of_pos hCa, hu] at de
  set d := div64M .nearest (f64w wC') z
  have hKa0 : 0 < K / A := div_pos (by linarith only [hK0]) hA0
  have hKa1 : K / A ≤ 1 := by rw [div_le_one hA0]; linarith only [hK1, h30]
  have hKalo : 1 / 2 ^ 67 ≤ K / A := by
    calc (1 : ℝ) / 2 ^ 67 ≤ 1 / 3 / 2 ^ 65 := by norm_num
      _ ≤ _ := div_le_div₀ (by linarith only [hK0]) hK0 hA0 hA65
  have hCK : |val (f64w wC') / A - K / A| ≤ 1 / 2 ^ 45 * (K / A) := by
    rw [← sub_div, abs_div, abs_of_pos hA0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ce hA0.le
  have hdK : |val d - K / A| ≤ 1 / 2 ^ 44 * (K / A) := by
    have h1 := abs_sub_le (val d) (val (f64w wC') / A) (K / A)
    have h2 := le_abs_self (val (f64w wC') / A - K / A)
    linarith only [h1, h2, de, hCK, hKa0]
  -- q = c·g
  set Q := K / A * farG V with hQ
  have hdb : |val d| ≤ 2 * (K / A) := by
    have := abs_sub_abs_le_abs_sub (val d) (K / A)
    rw [abs_of_pos hKa0] at this; linarith only [this, hdK, hKa0]
  have hgb : |val g| ≤ 2 := by
    obtain ⟨q1, q2⟩ := abs_le.1 hG
    rw [abs_le]; constructor <;> linarith only [q1, q2, hG1, hG2]
  have hdg : |val d * val g| ≤ 4 * (K / A) := by
    rw [abs_mul]; have := mul_le_mul hdb hgb (abs_nonneg _) (by linarith only [hKa0])
    linarith only [this]
  obtain ⟨qf, qe⟩ := mulM_err (m := .nearest) df gf (big _ (by linarith only [hdg, hKa1]))
  rw [hu] at qe
  set q := mul64M .nearest d g
  have hQlo : 9 / 10 * (K / A) ≤ Q := by
    rw [hQ, mul_comm (K / A)]; exact mul_le_mul_of_nonneg_right hG1 hKa0.le
  have hQ0 : 0 < Q := by linarith only [hQlo, hKa0]
  have hqQ : |val q - Q| ≤ 1 / 2 ^ 40 * Q := by
    have t1 := abs_sub_le (val q) (val d * val g) Q
    have t2 : |(val d - K / A) * val g| ≤ 1 / 2 ^ 44 * (K / A) * 2 := by
      rw [abs_mul]; exact mul_le_mul hdK hgb (abs_nonneg _) (by positivity)
    have t3 : |K / A * (val g - farG V)| ≤ K / A * (1 / 2 ^ 48) := by
      rw [abs_mul, abs_of_pos hKa0]; exact mul_le_mul_of_nonneg_left hG hKa0.le
    have t4 := abs_add_le ((val d - K / A) * val g) (K / A * (val g - farG V))
    rw [show (val d - K / A) * val g + K / A * (val g - farG V) = val d * val g - Q by
      rw [hQ]; ring] at t4
    have t5 : 2 * η ≤ 1 / 2 ^ 60 * (K / A) := by
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 67) := by norm_num
      linarith only [this, hη, hKalo]
    linarith only [t1, t2, t3, t4, t5, qe, hdg, hQlo, hKa0]
  have hqp : 0 < val q := by have := (abs_le.1 hqQ).1; linarith only [this, hQ0]
  have hQ1 : Q ≤ 1 := by
    have := mul_le_mul hKa1 hG2 (by linarith only [hG1]) zero_le_one
    rw [hQ]; linarith only [this]
  have hlQ := log_mid (Q := Q) (by
    have : (1 : ℝ) / 2 ^ 70 ≤ 9 / 10 * (1 / 2 ^ 67) := by norm_num
    linarith only [this, hQlo, hKalo]) hQ1
  have hlq := abs_log_sub_le hQ0 (by norm_num) hqQ
  -- l = log q
  obtain ⟨lf, le⟩ := hL.1 q qf hqp
  have hlqb : |Real.log (val q)| ≤ 71 := by
    have := abs_sub_abs_le_abs_sub (Real.log (val q)) (Real.log Q)
    linarith only [this, hlQ, hlq]
  have hul : F64.ulp (Real.log (val q)) ≤ 1 / 2 ^ 40 := by
    have hz : Real.log (val q) ≠ 0 := by
      have hK30 : K / A ≤ 1 / 30 := by
        rw [div_le_iff₀ hA0]; linarith only [hK1, h30]
      have hQ30 := mul_le_mul hK30 hG2 (by linarith only [hG1]) (by norm_num)
      have h1 := Real.log_le_sub_one_of_pos hqp
      have h2 := (abs_le.1 hqQ).2
      have h3 : 1 / 2 ^ 40 * Q ≤ 1 / 2 * Q := mul_le_mul_of_nonneg_right (by norm_num) hQ0.le
      have : Real.log (val q) < 0 := by
        rw [← hQ] at hQ30; linarith only [h1, h2, h3, hQ30]
      exact this.ne
    have h := ulp_le_of_lt (E := 7) hz (by norm_num) (by
      refine lt_of_le_of_lt hlqb ?_; norm_num)
    exact h.trans (by norm_num)
  rw [zpow_one] at le
  set l := L q
  have hlb : |val l| ≤ 72 := by
    have := abs_sub_abs_le_abs_sub (val l) (Real.log (val q))
    linarith only [this, le, hul, hlqb]
  -- h = s/2, exactly
  have hhalf : A * A * (1 / 2) ≤ 2 ^ 130 := by linarith only [hs3, hs1]
  obtain ⟨xf, xv⟩ := mulM_err (m := .nearest) sf hf (by
    rw [sv', hv, abs_of_pos (by positivity), h1023]; exact hhalf.trans (by norm_num))
  rw [sv', hv, hu, abs_of_pos (by positivity : 0 < A * A * (1 / 2))] at xv
  set X := mul64M .nearest s (f64w wHalf)
  obtain ⟨x1, x2⟩ := abs_le.1 xv
  -- y = l - h
  obtain ⟨l1, l2⟩ := abs_le.1 hlb
  have hXb : |val l - val X| ≤ 2 * (A * A) := by
    rw [abs_le]; constructor <;> linarith only [l1, l2, x1, x2, hη', hs1]
  obtain ⟨yf, ye⟩ := subM_err (m := .nearest) lf xf (by
    rw [h1023]; refine hXb.trans ?_
    have : 2 * (2 : ℝ) ^ 130 ≤ 2 ^ 1023 := by norm_num
    linarith only [this, hs3])
  rw [hu] at ye
  set F := logNdtrR (-A)
  have hAA : 1 / A ^ 2 = V := by rw [hV, pow_two]
  rw [hAA, ← hQ, pow_two] at hfar
  obtain ⟨f1, f2⟩ := abs_le.1 hfar
  have hQn : Real.log Q ≤ 0 := Real.log_nonpos hQ0.le hQ1
  have hQl := (abs_le.1 hlQ).1
  norm_num at f1 f2
  have hF : A * A / 2 - 1 ≤ |F| := by
    rw [abs_of_nonpos (by linarith only [f2, hQn, hs1])]; linarith only [f2, hQn]
  have hFe : |val (sub64M .nearest l X) - F| ≤ 1 / 2 ^ 26 * |F| := by
    have t1 := abs_sub_le (val (sub64M .nearest l X)) (val l - val X) F
    have t2 := abs_sub_le (val l) (Real.log (val q)) (Real.log Q)
    have t3 : val l - val X - F = (val l - Real.log Q) - (val X - A * A * (1 / 2)) -
        (F - (-(A * A / 2) + Real.log Q)) := by ring
    have t4 := abs_sub ((val l - Real.log Q) - (val X - A * A * (1 / 2)))
        (F - (-(A * A / 2) + Real.log Q))
    have t5 := abs_sub (val l - Real.log Q) (val X - A * A * (1 / 2))
    rw [t3] at t1
    have : (2 : ℝ) * (1 / 2 ^ 40) ≤ 1 / 10 ^ 9 := by norm_num
    norm_num at hfar t1 t2 t4 t5 ye xv le hul hlq hXb hF hη' ⊢
    linarith only [t1, t2, t4, t5, ye, xv, le, hul, hlq, hfar, hXb, hF, hs1, hη']
  have hy2 : |val (sub64M .nearest l X)| ≤ F32.maxR := by
    have hm : F32.maxR = 16777215 * 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_cast
    have t1 := abs_sub_abs_le_abs_sub (val (sub64M .nearest l X)) (val l - val X)
    have t2 : |val l - val X| ≤ A * A * (1 / 2) * (1 + 1 / 2 ^ 52) + 100 := by
      rw [abs_le]; constructor <;> linarith only [l1, l2, x1, x2, hη', hs1]
    rw [hm]
    have hnum : (11863282 * 2 ^ 41) * (11863282 * 2 ^ 41) * (1 / 2) * (1 + 1 / 2 ^ 40) + 1000 ≤
        (16777215 * 2 ^ 104 : ℝ) := by norm_num
    have hs2' := mul_le_mul_of_nonneg_right hs2 (by positivity : (0 : ℝ) ≤ 1 / 2 * (1 + 1 / 2 ^ 40))
    linarith only [t1, t2, ye, hs2', hnum, hη', hs1, hXb]
  refine ⟨yf, hFe, hy2, ?_⟩
  have hnum : (11863282 * 2 ^ 41) * (11863282 * 2 ^ 41) * (1 / 2) + 1000 ≤ (2 ^ 128 : ℝ) := by norm_num
  linarith only [f1, hQl, hs2, hnum]

end Mathri.Special.LogNdtr
