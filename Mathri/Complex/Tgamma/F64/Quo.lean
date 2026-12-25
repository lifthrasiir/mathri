/-
The quotient `K·n/d` of the binary64 `ctgamma` (`div_rl`), and how a relative error of the modulus
becomes ulps (`Rl.nclose`).
-/
module

public import Mathri.Complex.Tgamma.F64.Parts
public import Mathri.Complex.Norm
import Mathri.Complex.Tgamma.Trans
import Mathri.F64.Ops
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Tgamma

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (rn_err halfSub)

set_option exponentiation.threshold 2000

/-- A relative error in units of `2^-53` is one in ulps of the modulus. -/
theorem Rl.nclose {w : Binary64 × Binary64} {v : ℂ} {k e : ℝ} (h : Rl w v k) (hk : 0 ≤ k) (he : k ≤ e) :
    NClose64 w v e := by
  have hb : k * (1 / 2 ^ 53) * ‖v‖ ≤ e * F64.ulp ‖v‖ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_ulp (norm_nonneg v)) hk).trans
      (mul_le_mul_of_nonneg_right he (ulp64_nonneg _))
  exact ⟨.inl ⟨h.1.1, ((Complex.abs_re_le_norm (c64 w - v)).trans h.2).trans hb⟩,
    .inl ⟨h.1.2, ((Complex.abs_im_le_norm (c64 w - v)).trans h.2).trans hb⟩⟩

/-- A quotient of approximations. -/
theorem quot_pert {N D ν δ : ℂ} {j k : ℝ} (hν : ‖N - ν‖ ≤ j * (1 / 2 ^ 53) * ‖ν‖)
    (hδ : ‖D - δ‖ ≤ k * (1 / 2 ^ 53) * ‖δ‖) (hj : 0 ≤ j) (hk : 0 ≤ k) (hj' : j ≤ 2 ^ 11) (hk' : k ≤ 2 ^ 11)
    (d0 : δ ≠ 0) : D ≠ 0 ∧ ‖N / D - ν / δ‖ ≤ (j + k + 1 / 1000) * (1 / 2 ^ 53) * ‖ν / δ‖ := by
  have n0 := norm_pos_iff.2 d0
  have a := norm_sub_norm_le δ D
  rw [norm_sub_rev] at a
  have hk1 : k * (1 / 2 ^ 53) ≤ 1 / 2 ^ 42 := by norm_num at hk' ⊢; linarith only [hk']
  have b : (1 - 1 / 2 ^ 42) * ‖δ‖ ≤ ‖D‖ := by linarith only [a, hδ, mul_le_mul_of_nonneg_right hk1 n0.le]
  have D0 : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) b
  have D1 := norm_pos_iff.1 D0
  refine ⟨D1, ?_⟩
  have e : N / D - ν / δ = ((N - ν) - ν / δ * (D - δ)) / D := by field_simp; ring
  rw [e, norm_div, div_le_iff₀ D0]
  have c := norm_sub_le (N - ν) (ν / δ * (D - δ))
  rw [norm_mul] at c
  have q0 := norm_nonneg (ν / δ)
  have c2 := mul_le_mul_of_nonneg_left hδ q0
  have en : ‖ν‖ = ‖ν / δ‖ * ‖δ‖ := by rw [norm_div]; field_simp
  rw [en] at hν
  have key := mul_le_mul_of_nonneg_left b (mul_nonneg (by positivity : 0 ≤ (j + k + 1 / 1000) * (1 / 2 ^ 53)) q0)
  refine le_trans ?_ key
  have q1 := mul_nonneg q0 n0.le
  generalize ‖ν / δ‖ = q at *
  have f : (j + k) * (1 / 2 ^ 53) ≤ (j + k + 1 / 1000) * (1 / 2 ^ 53) * (1 - 1 / 2 ^ 42) := by
    norm_num at hj' hk' ⊢; linarith only [hj', hk']
  have g := mul_le_mul_of_nonneg_right f q1
  linarith only [c, hν, c2, g]

namespace F64

/-- The conjugate. -/
private theorem conj_fin {d : Binary64 × Binary64} (h : Fin2 d) :
    Fin2 (d.1, -d.2) ∧ c64 (d.1, -d.2) = (starRingEnd ℂ) (c64 d) :=
  ⟨⟨h.1, F64.neg_fin h.2⟩, Complex.ext rfl (F64.val_neg h.2)⟩

/-- A part of the quotient, times `K`. -/
private theorem part {a D K : Binary64} {N c q : ℝ} (fa : Fin64 a) (fD : Fin64 D) (hN : Mid N)
    (hD : |val D - N| ≤ 2001 / 1000 * (1 / 2 ^ 53) * N) (hq : |val a / N| ≤ q) (q1 : q ≤ 2 ^ 900)
    (hK : Fin64 K ∧ |val K - c| ≤ 1 / 2 * (1 / 2 ^ 53) * c) (c0 : 0 < c) (c1 : c ≤ 2 ^ 20) :
    Fin64 (a / D * K) ∧ |val (a / D * K) - val a / N * c| ≤
      1 / 2 ^ 979 + 4504 / 1000 * (1 / 2 ^ 53) * |val a / N * c| := by
  have p20 : (2 : ℝ) ^ 921 = 2 ^ 900 * 2 ^ 20 * 2 := by rw [← pow_add, ← pow_succ]
  obtain ⟨f, e⟩ := quo_near fa fD hN hD (hq.trans (q1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have hs := half_small.1
  have h1000 : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 21 * (1 / 2 ^ 979) := by
    rw [one_div_mul_one_div, ← pow_add]
  rw [h1000] at hs
  set t := val a / N with ht
  have t0 := abs_nonneg t
  have K1 : |val K| ≤ (1 + 1 / 2 ^ 53) * c := by
    have := abs_sub_abs_le_abs_sub (val K) c
    rw [abs_of_pos c0] at this; norm_num [-abs_mul] at hK ⊢; linarith only [this, hK.2, c0]
  have d : val (a / D) * val K - t * c = (val (a / D) - t) * val K + t * (val K - c) := by ring
  have d1 := abs_add_le ((val (a / D) - t) * val K) (t * (val K - c))
  rw [← d, abs_mul, abs_mul] at d1
  have d2 := mul_le_mul e K1 (abs_nonneg _) (by have := half_small.2.2; positivity)
  have d3 := mul_le_mul_of_nonneg_left hK.2 t0
  have T0 : (0 : ℝ) < 1 / 2 ^ 979 := by positivity
  have T1 : (1 : ℝ) / 2 ^ 979 ≤ 1 / 2 ^ 100 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h0 := half_small.2.2
  have hc := mul_le_mul hs c1 c0.le (by positivity)
  have tc := mul_nonneg t0 c0.le
  have d4 : |val (a / D) * val K - t * c| ≤ 6 / 10 * (1 / 2 ^ 979) + 3503 / 1000 * (1 / 2 ^ 53) * (|t| * c) := by
    generalize (1 : ℝ) / 2 ^ 979 = T at *
    norm_num [-abs_mul] at d1 d2 d3 hc ⊢
    linarith only [d1, d2, d3, hc, tc, c0, T0, h0]
  have tc1 : |t| * c ≤ 2 ^ 900 * 2 ^ 20 :=
    mul_le_mul (hq.trans q1) c1 c0.le (by positivity)
  have d5 := abs_sub_abs_le_abs_sub (val (a / D) * val K) (t * c)
  have atc : |t * c| = |t| * c := by rw [abs_mul, abs_of_pos c0]
  rw [atc] at d5 ⊢
  have d6 : |val (a / D) * val K| ≤ (1 + 1 / 2 ^ 50) * (|t| * c) + 6 / 10 * (1 / 2 ^ 979) := by
    generalize (1 : ℝ) / 2 ^ 979 = T at *
    norm_num [-abs_mul] at d4 ⊢; linarith only [d4, d5, tc]
  have g := F64.mul_fin f hK.1 (d6.trans (by
    refine le_trans ?_ (show (2 : ℝ) ^ 921 ≤ 2 ^ (1023 : ℤ) by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [p20]
    have : (1 : ℝ) ≤ 2 ^ 900 * 2 ^ 20 := by rw [← pow_add]; exact one_le_pow₀ (by norm_num)
    generalize (2 : ℝ) ^ 900 * 2 ^ 20 = M at *
    have T2 := T1.trans (by norm_num : (1 : ℝ) / 2 ^ 100 ≤ 1 / 100)
    norm_num [-abs_mul] at tc1 ⊢; linarith only [tc1, T2, this]))
  refine ⟨g, ?_⟩
  have r := rn_err (val (a / D) * val K)
  rw [← F64.mul_val g] at r
  have s := abs_sub_le (val (a / D * K)) (val (a / D) * val K) (t * c)
  generalize (1 : ℝ) / 2 ^ 979 = T at *
  norm_num [-abs_mul] at r d4 d6 hs ⊢
  linarith only [r, s, d4, d6, hs, tc, T0]

/-- A modulus in the middle of the range. -/
def Mod (N : ℝ) : Prop := 1 / 2 ^ 400 ≤ N ∧ N ≤ 2 ^ 400

theorem Mod.mul_mid {a b : ℝ} (ha : Mod a) (hb : Mod b) : Mid (a * b) := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha.1
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  refine pow_mid (a := 800) (b := 800) (by norm_num) (by norm_num) ?_ ?_
  · have := mul_le_mul ha.1 hb.1 (by positivity) a0.le
    rwa [one_div_mul_one_div, ← pow_add] at this
  · have := mul_le_mul ha.2 hb.2 b0.le (by positivity)
    rwa [← pow_add] at this

/-- Close to a modulus of the middle, a modulus is as good. -/
private theorem near_mid {w : Binary64 × Binary64} {v : ℂ} {k : ℝ} (h : Rl w v k) (hk' : k ≤ 2 ^ 11)
    (hv : Mod ‖v‖) : 1 / 2 ^ 401 ≤ ‖c64 w‖ ∧ ‖c64 w‖ ≤ 2 ^ 401 := by
  have n0 := norm_nonneg v
  have a := norm_sub_norm_le v (c64 w)
  rw [norm_sub_rev] at a
  have b := h.norm_le
  have c := h.2
  have q : k * (1 / 2 ^ 53) ≤ 1 / 2 ^ 42 := by norm_num at hk' ⊢; linarith only [hk']
  have q' := mul_le_mul_of_nonneg_right q n0
  rw [pow_succ, one_div, mul_inv, ← one_div, ← one_div]
  obtain ⟨m1, m2⟩ := hv
  generalize (1 : ℝ) / 2 ^ 400 = s at m1 ⊢
  generalize (2 : ℝ) ^ 400 = t at m2 ⊢
  norm_num at q' ⊢
  norm_num at c b
  constructor <;> linarith only [a, b, c, q', m1, m2, n0]

/-- **The quotient.** -/
theorem div_rl {n d : Binary64 × Binary64} {K : Binary64} {ν δ : ℂ} {j k c : ℝ} (hn : Rl n ν j)
    (hd : Rl d δ k) (hj : 0 ≤ j) (hk : 0 ≤ k) (hj' : j ≤ 2 ^ 11) (hk' : k ≤ 2 ^ 11) (mn : Mod ‖ν‖)
    (md : Mod ‖δ‖) (hK : Fin64 K ∧ |val K - c| ≤ 1 / 2 * (1 / 2 ^ 53) * c) (c0 : 1 / 2 ^ 20 ≤ c)
    (c1 : c ≤ 2 ^ 20) : Rl (divF n d K) (ν / δ * c) (j + k + 71 / 10) := by
  have cp : 0 < c := lt_of_lt_of_le (by positivity) c0
  have dp : 0 < ‖δ‖ := lt_of_lt_of_le (by positivity) md.1
  have np : 0 < ‖ν‖ := lt_of_lt_of_le (by positivity) mn.1
  obtain ⟨D0, hq⟩ := quot_pert hn.2 hd.2 hj hk hj' hk' (norm_pos_iff.1 dp)
  obtain ⟨n1, n2⟩ := near_mid hn hj' mn
  obtain ⟨d1, d2⟩ := near_mid hd hk' md
  obtain ⟨cf, ce⟩ := conj_fin hd.1
  have cn : ‖c64 (d.1, -d.2)‖ = ‖c64 d‖ := by rw [ce, RCLike.norm_conj]
  have hf := (Rl.exact hn.1).mul (Rl.exact cf) le_rfl le_rfl (by norm_num) (by norm_num)
    (by
      rw [cn]
      refine pow_mid (a := 802) (b := 802) (by norm_num) (by norm_num) ?_ ?_
      · have := mul_le_mul n1 d1 (by positivity) (norm_nonneg _)
        rwa [one_div_mul_one_div, ← pow_add] at this
      · have := mul_le_mul n2 d2 (norm_nonneg _) (by positivity)
        rwa [← pow_add] at this) (l := 2512 / 1000) (by norm_num)
  have mN : Mid (‖c64 d‖ ^ 2) := by
    refine pow_mid (a := 802) (b := 802) (by norm_num) (by norm_num) ?_ ?_
    · have := pow_le_pow_left₀ (by positivity) d1 2
      rwa [one_div_pow, ← pow_mul] at this
    · have := pow_le_pow_left₀ (norm_nonneg _) d2 2
      rwa [← pow_mul] at this
  obtain ⟨fD, eD⟩ := nsq_near hd.1 mN
  have N0 := (mid_tiny mN).1
  change Fin2 (cmF n (d.1, -d.2)) ∧ _ at hf
  obtain ⟨ff, ef⟩ := hf
  -- the size of `f/N`
  have eN : c64 n * c64 (d.1, -d.2) / ((‖c64 d‖ ^ 2 : ℝ) : ℂ) = c64 n / c64 d := by
    rw [ce, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    have : (starRingEnd ℂ) (c64 d) ≠ 0 := (map_ne_zero _).2 D0
    field_simp
  have qs : ‖c64 (cmF n (d.1, -d.2)) / ((‖c64 d‖ ^ 2 : ℝ) : ℂ) - c64 n / c64 d‖ ≤
      2512 / 1000 * (1 / 2 ^ 53) * ‖c64 n / c64 d‖ := by
    rw [← eN, ← sub_div, norm_div, norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ef (norm_nonneg _)
  set Q := c64 (cmF n (d.1, -d.2)) / ((‖c64 d‖ ^ 2 : ℝ) : ℂ) with hQ
  have Qre : Q.re = val (cmF n (d.1, -d.2)).1 / ‖c64 d‖ ^ 2 := by rw [hQ, Complex.div_ofReal_re]; rfl
  have Qim : Q.im = val (cmF n (d.1, -d.2)).2 / ‖c64 d‖ ^ 2 := by rw [hQ, Complex.div_ofReal_im]; rfl
  have q0 := norm_nonneg (ν / δ)
  have b1 := norm_sub_norm_le (c64 n / c64 d) (ν / δ)
  have b2 := norm_sub_norm_le Q (c64 n / c64 d)
  have sj : (j + k + 1 / 1000) * (1 / 2 ^ 53) ≤ 1 / 2 ^ 40 := by
    norm_num [-norm_div, -Complex.norm_div] at hj' hk' ⊢; linarith only [hj', hk']
  have b3 : ‖c64 n / c64 d‖ ≤ (1 + 1 / 2 ^ 40) * ‖ν / δ‖ := by
    linarith only [b1, hq, mul_le_mul_of_nonneg_right sj q0]
  have b4 : ‖Q‖ ≤ (1 + 1 / 2 ^ 39) * ‖ν / δ‖ := by
    norm_num [-norm_div, -Complex.norm_div] at qs b3 ⊢; linarith only [b2, qs, b3, q0]
  have qub : ‖ν / δ‖ ≤ 2 ^ 800 := by
    rw [norm_div, div_le_iff₀ dp]
    have h1 := mul_le_mul_of_nonneg_left md.1 (show (0 : ℝ) ≤ 2 ^ 800 by positivity)
    refine mn.2.trans (le_trans (le_of_eq ?_) h1)
    rw [show (800 : ℕ) = 400 + 400 by norm_num, pow_add]; field_simp
  have qlb : 1 / 2 ^ 800 ≤ ‖ν / δ‖ := by
    rw [norm_div, le_div_iff₀ dp]
    have h1 := mul_le_mul_of_nonneg_left md.2 (show (0 : ℝ) ≤ 1 / 2 ^ 800 by positivity)
    refine h1.trans (le_trans (le_of_eq ?_) mn.1)
    rw [show (800 : ℕ) = 400 + 400 by norm_num, pow_add]; field_simp
  have b5 : ‖Q‖ ≤ 2 ^ 900 := by
    have : (2 : ℝ) ^ 900 = 2 ^ 100 * 2 ^ 800 := by rw [← pow_add]
    rw [this]
    generalize (2 : ℝ) ^ 800 = M at *
    norm_num [-norm_div, -Complex.norm_div] at b4 ⊢; linarith only [b4, qub, q0]
  obtain ⟨f1, e1⟩ := part (c := c) ff.1 fD mN eD (by rw [← Qre]; exact (Complex.abs_re_le_norm Q).trans b5)
    le_rfl hK cp c1
  obtain ⟨f2, e2⟩ := part (c := c) ff.2 fD mN eD (by rw [← Qim]; exact (Complex.abs_im_le_norm Q).trans b5)
    le_rfl hK cp c1
  rw [← Qre] at e1
  rw [← Qim] at e2
  refine ⟨⟨f1, f2⟩, ?_⟩
  have nn : ∀ z : ℂ, ‖z * (c : ℂ)‖ = ‖z‖ * c := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos cp]
  have E := norm_parts (z := c64 (divF n d K) - Q * c) (w := Q * c) (c := 1 / 2 ^ 979)
    (k := 4504 / 1000 * (1 / 2 ^ 53)) (by positivity) (by positivity)
    (by rw [Complex.sub_re, Complex.re_mul_ofReal]; exact e1)
    (by rw [Complex.sub_im, Complex.im_mul_ofReal]; exact e2)
  rw [nn] at E
  have t1 := norm_sub_le_norm_sub_add_norm_sub (c64 (divF n d K)) (Q * c) (ν / δ * c)
  have t2 := norm_sub_le_norm_sub_add_norm_sub Q (c64 n / c64 d) (ν / δ)
  rw [← sub_mul, nn] at t1
  rw [nn]
  have t3 := mul_le_mul_of_nonneg_right t2 cp.le
  have q1 := mul_le_mul_of_nonneg_right qs cp.le
  have q2 := mul_le_mul_of_nonneg_right hq cp.le
  have q3 := mul_le_mul_of_nonneg_right b3 cp.le
  have q4 := mul_le_mul_of_nonneg_right b4 cp.le
  have qc := mul_nonneg q0 cp.le
  have T : 1 / 2 ^ 979 ≤ 1 / 2 ^ 70 * (‖ν / δ‖ * c) := by
    have := mul_le_mul qlb c0 (by positivity) q0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    rw [one_div_mul_one_div, one_div_mul_one_div, ← pow_add, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 979 = T at *
  norm_num [-norm_div, -Complex.norm_div] at E q1 q2 q3 q4 T ⊢
  linarith only [t1, E, t3, q1, q2, q3, q4, qc, T]

end Mathri.Complex.Tgamma.F64
