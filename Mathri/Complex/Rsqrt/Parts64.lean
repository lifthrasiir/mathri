/-
Both parts of `1/√z` in binary64, in magnitude: with the larger part `T` of `√z` and `h = c·|z|`
(`Mathri.Complex.Sqrt.Scaled`), `(T/h) c` and `(|y|/(2T)/h) c`, without overflow and with no underflow
that matters: where `z` is small (`c = 2^119`), `c|y|` takes the place of the last product.
-/
module

public import Mathri.Complex.Sqrt.Parts64
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Rsqrt

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64)
open Hypot (norm)

/-- `T/|z|`. -/
def bF (T H : Binary64) (s : Bool) : Binary64 := abs64F (T / H * cF s)

/-- `|y|/(2T|z|)`. -/
def qF (Y T H : Binary64) (s : Bool) : Binary64 := (if s then Y * cF s else Y) / dblF T / H
def rF (Y T H : Binary64) (s : Bool) : Binary64 :=
  abs64F (if s then qF Y T H s else qF Y T H s * cF s)

variable {h : Fn2D} {X Y T H : Binary64} {s : Bool}

theorem sqBig_sq_le (x y : ℝ) : norm x y / 2 ≤ sqBig x y ^ 2 ∧ sqBig x y ^ 2 ≤ norm x y := by
  rw [sqBig_sq]
  have h1 := abs_le_norm x y
  have h2 := abs_nonneg x
  constructor <;> linarith only [h1, h2]

private theorem lo_1021 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 / 2 ^ 1000 := by
  rw [zpow_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [show ((2 : ℝ) ^ (1021 : ℤ)) = 2 ^ 1021 from zpow_ofNat 2 1021]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem hi_1022 : (2 : ℝ) ^ 1000 ≤ 2 ^ (1022 : ℤ) := by
  rw [show ((2 : ℝ) ^ (1022 : ℤ)) = 2 ^ 1022 from zpow_ofNat 2 1022]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem nml_of {v : ℝ} (h0 : 0 < v) (h1 : 1 / 2 ^ 1000 ≤ v) (h2 : v ≤ 2 ^ 1000) : Nml v := by
  unfold Nml
  rw [abs_of_pos h0]
  exact ⟨lo_1021.trans h1, h2.trans hi_1022⟩

private theorem sq_range {t : ℝ} {n : ℕ} (h0 : 0 < t) (h1 : 1 / 2 ^ (2 * n) ≤ t ^ 2)
    (h2 : t ^ 2 ≤ 2 ^ (2 * n)) : 1 / 2 ^ n ≤ t ∧ t ≤ 2 ^ n := by
  constructor
  · refine le_of_sq_le_sq ?_ h0.le
    rw [div_pow, one_pow, ← pow_mul, mul_comm n 2]; exact h1
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, mul_comm n 2]; exact h2

private theorem step {n m k : ℕ} (hn : n ≤ 10) (hm : m ≤ 10) (hk : n + m + 1 ≤ k) :
    (n * U + m * U) / (1 - m * U) ≤ 1 / 4 ∧
      (n * U + m * U) / (1 - m * U) + 2 ^ (-53 : ℤ) * (1 + (n * U + m * U) / (1 - m * U)) ≤ k * U := by
  have hU : U = 1 / 2 ^ 53 + 1 / 2 ^ 73 := by unfold U; norm_num
  have hn' : (n : ℝ) ≤ 10 := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ 10 := by exact_mod_cast hm
  have hk' : (n : ℝ) + m + 1 ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hU0 := U_pos
  have a1 := mul_le_mul_of_nonneg_right hn' hU0.le
  have a2 := mul_le_mul_of_nonneg_right hm' hU0.le
  have a3 := mul_nonneg hn0 hU0.le
  have a4 := mul_nonneg hm0 hU0.le
  have a5 := mul_le_mul_of_nonneg_right hk' hU0.le
  have a6 : ((n : ℝ) + m + 1) * U = n * U + m * U + U := by ring
  rw [a6] at a5
  generalize (n : ℝ) * U = p at *
  generalize (m : ℝ) * U = q at *
  have hU1 : U ≤ 1 / 2 ^ 52 := by rw [hU]; norm_num
  have q1 : q ≤ 1 / 2 ^ 48 := by linarith only [a2, hU1]
  have p1 : p ≤ 1 / 2 ^ 48 := by linarith only [a1, hU1]
  have key : (p + q) / (1 - q) ≤ p + q + 1 / 2 ^ 90 := by
    rw [div_le_iff₀ (by linarith only [q1])]
    have h1 := mul_le_mul_of_nonneg_left q1 (add_nonneg a3 a4)
    nlinarith only [h1, q1, p1, a3, a4]
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  constructor
  · linarith only [key, p1, q1]
  · linarith only [key, p1, q1, a5, hU]

/-- The setting: a finite `z ≠ 0` and the results that the quotients start from. -/
structure Setup (X Y T H : Binary64) (s : Bool) : Prop where
  hX : Fin64 X
  hY : Fin64 Y
  py : 0 ≤ val Y
  ok : ScOk s |val X| |val Y|
  nz : ¬ (val X = 0 ∧ val Y = 0)
  hT : Rel T (sqBig (val X) (val Y)) (2 * U)
  hH : Rel H (cR s * norm (val X) (val Y)) ((1 : ℕ) * U)

/-- The ranges of `|z|` and of `T/h`. -/
theorem Setup.range (S : Setup X Y T H s) : 0 < norm (val X) (val Y) ∧
    1 / 2 ^ 545 ≤ sqBig (val X) (val Y) / (cR s * norm (val X) (val Y)) ∧
    sqBig (val X) (val Y) / (cR s * norm (val X) (val Y)) ≤ 2 ^ 545 := by
  obtain ⟨r1, r2⟩ := cn_range S.hX S.hY S.ok S.nz
  obtain ⟨b1, b2⟩ := sqBig_sq_le (val X) (val Y)
  have hB := sqBig_pos S.nz
  have hc := cR_pos s
  have hcN : 0 < cR s * norm (val X) (val Y) := lt_of_lt_of_le (by positivity) r1
  have hN : 0 < norm (val X) (val Y) := (mul_pos_iff_of_pos_left hc).1 hcN
  have cl : (1 : ℝ) / 2 ^ 61 ≤ cR s := by cases s <;> unfold cR <;> norm_num
  have cu : cR s ≤ 2 ^ 119 := by cases s <;> unfold cR <;> norm_num
  refine ⟨hN, ?_⟩
  generalize norm (val X) (val Y) = N at *
  generalize sqBig (val X) (val Y) = B at *
  generalize cR s = c at *
  have e : (B / (c * N)) ^ 2 = B ^ 2 / N * (1 / (c * (c * N))) := by field_simp
  have i1 : 1 / 2 ≤ B ^ 2 / N := by rw [le_div_iff₀ hN]; linarith only [b1]
  have i2 : B ^ 2 / N ≤ 1 := by rw [div_le_one hN]; exact b2
  have j1 : 1 / 2 ^ 1083 ≤ 1 / (c * (c * N)) := by
    refine one_div_le_one_div_of_le (mul_pos hc hcN) ?_
    rw [show 1083 = 119 + 964 from rfl, pow_add]
    exact mul_le_mul cu r2 hcN.le (by positivity)
  have j2 : 1 / (c * (c * N)) ≤ 2 ^ 1016 := by
    rw [one_div_le (mul_pos hc hcN) (by positivity), show 1016 = 61 + 955 from rfl, pow_add,
      ← one_div_mul_one_div]
    exact mul_le_mul cl r1 (by positivity) hc.le
  refine sq_range (div_pos hB hcN) ?_ ?_
  · rw [e]
    refine le_trans ?_ (mul_le_mul i1 j1 (by positivity) (by positivity))
    rw [one_div_mul_one_div, ← pow_succ']
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · rw [e]
    refine (mul_le_mul i2 j2 (one_div_pos.2 (mul_pos hc hcN)).le (by norm_num)).trans ?_
    rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- **`T/|z|`**, within `5U`. -/
theorem bF_near (S : Setup X Y T H s) :
    Rel (bF T H s) (sqBig (val X) (val Y) / norm (val X) (val Y)) ((5 : ℕ) * U) := by
  obtain ⟨hN, r1, r2⟩ := S.range
  have hc := cR_pos s
  have hB := sqBig_pos S.nz
  have cl : (1 : ℝ) / 2 ^ 61 ≤ cR s := by cases s <;> unfold cR <;> norm_num
  have cu : cR s ≤ 2 ^ 119 := by cases s <;> unfold cR <;> norm_num
  obtain ⟨c1, c2⟩ := cF_spec s
  have hcN := mul_pos hc hN
  have hp := div_pos hB hcN
  have s1 := step (n := 2) (m := 1) (k := 4) (by norm_num) (by norm_num) (by norm_num)
  have h1 := lo_1021
  have q1 := Rel.div (l := (4 : ℕ) * U) S.hT S.hH
    hcN.ne' (by unfold U; norm_num) s1.1
    (.inr (nml_of hp (le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) r1)
      (r2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))) s1.2
  have hcf : Rel (cF s) (cR s) 0 := ⟨c1, by rw [c2]; simp⟩
  have ev : sqBig (val X) (val Y) / (cR s * norm (val X) (val Y)) * cR s =
      sqBig (val X) (val Y) / norm (val X) (val Y) := by field_simp
  have q2 := Rel.mul (l := (5 : ℕ) * U) q1 hcf
    (by unfold U; norm_num) (by unfold U; norm_num) (.inr (nml_of (mul_pos hp hc) (by
      refine le_trans ?_ (mul_le_mul r1 cl (by positivity) hp.le)
      rw [one_div_mul_one_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      ((mul_le_mul r2 cu hc.le (by positivity)).trans (by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))))) (by unfold U; norm_num)
  rw [ev] at q2
  obtain ⟨a1, a2⟩ := abs64F_spec q2.1
  refine ⟨a1, ?_⟩
  have hn := abs_abs_sub_abs_le (val (T / H * cF s)) (sqBig (val X) (val Y) / norm (val X) (val Y))
  have hv0 : 0 ≤ sqBig (val X) (val Y) / norm (val X) (val Y) := div_nonneg hB.le hN.le
  unfold bF
  rw [a2]
  refine le_trans ?_ q2.2
  rwa [abs_of_nonneg hv0] at hn

/-- `O/|z|` is within reach of the quotients. -/
private theorem oth_le (S : Setup X Y T H s) :
    sqOth (val X) (val Y) / (cR s * norm (val X) (val Y)) ≤ 2 ^ 545 ∧
      sqOth (val X) (val Y) / norm (val X) (val Y) ≤ 2 ^ 664 := by
  obtain ⟨hN, -, r2⟩ := S.range
  have hcN := mul_pos (cR_pos s) hN
  have cu : cR s ≤ 2 ^ 119 := by cases s <;> unfold cR <;> norm_num
  have h1 := (div_le_div_of_nonneg_right (sqOth_le (val X) (val Y)) hcN.le).trans r2
  refine ⟨h1, ?_⟩
  have e : sqOth (val X) (val Y) / norm (val X) (val Y) =
      sqOth (val X) (val Y) / (cR s * norm (val X) (val Y)) * cR s := by
    have := (cR_pos s).ne'
    field_simp
  rw [e]
  refine (mul_le_mul h1 cu (cR_pos s).le (by positivity)).trans ?_
  rw [← pow_add]

private theorem oth_eq (S : Setup X Y T H s) : sqOth (val X) (val Y) =
    val Y / (sqBig (val X) (val Y) + sqBig (val X) (val Y)) := by
  unfold sqOth; rw [abs_of_nonneg S.py]

private theorem dbl_near (S : Setup X Y T H s) :
    Rel (dblF T) (sqBig (val X) (val Y) + sqBig (val X) (val Y)) ((2 : ℕ) * U) :=
  dblF_near S.hT (sqBig_pos S.nz) (sqBig_le S.hX S.hY)

/-- Where `z` is small. -/
private theorem q_small (S : Setup X Y T H true) :
    Ab 5 eta (qF Y T H true) (sqOth (val X) (val Y) / norm (val X) (val Y)) := by
  obtain ⟨hN, -, -⟩ := S.range
  obtain ⟨r1, r2⟩ := cn_range S.hX S.hY S.ok S.nz
  have hB := sqBig_pos S.nz
  have hBB := add_pos hB hB
  have hc := cR_pos true
  obtain ⟨y1, -, y3⟩ := sc_near S.hY true ((mul_le_mul_of_nonneg_left
    (abs_le_norm' (val X) (val Y)) hc.le).trans r2)
  have y3 := y3 rfl
  have ho := oth_eq S
  have ev : cR true * val Y / (sqBig (val X) (val Y) + sqBig (val X) (val Y)) =
      cR true * sqOth (val X) (val Y) := by rw [ho]; ring
  have ec : cR true = 2 ^ 119 := rfl
  -- the bound `B ≤ 2`
  have hok : |val X| < 1 ∧ |val Y| < 1 := S.ok
  have b2 : sqBig (val X) (val Y) ≤ 2 := by
    have h1 := (sqBig_sq_le (val X) (val Y)).2
    have h2 := norm_le_add (val X) (val Y)
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [h1, h2, hok.1, hok.2]
  have hnm : cR true * val Y / (sqBig (val X) (val Y) + sqBig (val X) (val Y)) = 0 ∨
      Nml (cR true * val Y / (sqBig (val X) (val Y) + sqBig (val X) (val Y))) := by
    by_cases hy : val Y = 0
    · left; rw [hy, mul_zero, zero_div]
    · right
      have hy0 : 0 < val Y := lt_of_le_of_ne S.py (Ne.symm hy)
      have g := val_ge S.hY hy
      rw [abs_of_pos hy0] at g
      refine nml_of (div_pos (mul_pos hc hy0) hBB) ?_ ?_
      · rw [le_div_iff₀ hBB]
        calc (1 : ℝ) / 2 ^ 1000 * (sqBig (val X) (val Y) + sqBig (val X) (val Y))
            ≤ 1 / 2 ^ 1000 * 2 ^ 2 :=
              mul_le_mul_of_nonneg_left (by linarith only [b2]) (by positivity)
          _ ≤ 2 ^ (119 : ℤ) * 2 ^ (-1074 : ℤ) := by
              rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by rw [zpow_neg, one_div]; norm_cast,
                show (2 : ℝ) ^ 2 = 2 ^ (2 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num),
                ← zpow_add₀ (by norm_num)]
              exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ ≤ cR true * val Y := by
              rw [ec, show (2 : ℝ) ^ (119 : ℤ) = 2 ^ 119 by norm_cast]
              exact mul_le_mul_of_nonneg_left g (by positivity)
      · rw [ev, ec]
        calc (2 : ℝ) ^ 119 * sqOth (val X) (val Y) ≤ 2 ^ 119 * 2 :=
              mul_le_mul_of_nonneg_left ((sqOth_le _ _).trans b2) (by positivity)
          _ ≤ 2 ^ 1000 := by
              rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have s1 := step (n := 0) (m := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num)
  have q1 := Rel.div (l := (3 : ℕ) * U) (j := (0 : ℕ) * U) (a := Y * cF true)
    (x := cR true * val Y) ⟨y1, by rw [y3]; simp⟩ (dbl_near S) hBB.ne'
    (by unfold U; norm_num) s1.1 hnm s1.2
  rw [ev] at q1
  have o0 : 0 ≤ cR true * sqOth (val X) (val Y) := mul_nonneg hc.le (sqOth_nonneg _ _)
  have q2 : Ab 3 0 (Y * cF true / dblF T) (cR true * sqOth (val X) (val Y)) :=
    ⟨q1.1, o0, by rw [add_zero]; exact q1.2.trans_eq (by rw [abs_of_nonneg o0])⟩
  have e2 : cR true * sqOth (val X) (val Y) / (cR true * norm (val X) (val Y)) =
      sqOth (val X) (val Y) / norm (val X) (val Y) := mul_div_mul_left _ _ hc.ne'
  have q3 := Ab.div q2 S.hH (mul_pos hc hN) (by norm_num) le_rfl (by
    rw [e2]; exact (oth_le S).2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [zero_div]; norm_num)
  rw [e2] at q3
  exact ⟨q3.fin, q3.nn, q3.err.trans (le_of_eq (by rw [zero_div, zero_mul, zero_add eta]))⟩

/-- Where it is not: before the last product. -/
private theorem q_big (S : Setup X Y T H false) :
    Ab 5 (eta / (cR false * norm (val X) (val Y)) * (1 + 1 / 2 ^ 40) + eta) (qF Y T H false)
      (sqOth (val X) (val Y) / (cR false * norm (val X) (val Y))) := by
  obtain ⟨hN, -, -⟩ := S.range
  obtain ⟨r1, -⟩ := cn_range S.hX S.hY S.ok S.nz
  have hB := sqBig_pos S.nz
  have hBB := add_pos hB hB
  have ho := oth_eq S
  have q1 := Ab.div (n := 0) (e := 0) (a := Y) (r := val Y) ⟨S.hY, S.py, by simp⟩ (dbl_near S) hBB
    (by norm_num) le_rfl (by
      rw [← ho]
      exact ((sqOth_le _ _).trans (sqBig_le S.hX S.hY)).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by rw [zero_div]; norm_num)
  rw [← ho] at q1
  have q2 : Ab 3 eta (Y / dblF T) (sqOth (val X) (val Y)) :=
    ⟨q1.fin, q1.nn, q1.err.trans (le_of_eq (by rw [zero_div, zero_mul, zero_add eta]))⟩
  refine Ab.div q2 S.hH (mul_pos (cR_pos false) hN) (by norm_num) eta_pos.le
    ((oth_le S).1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) ?_
  rw [div_le_one (mul_pos (cR_pos false) hN)]
  refine le_trans ?_ r1
  unfold eta
  rw [zpow_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [show ((2 : ℝ) ^ (1075 : ℤ)) = 2 ^ 1075 from zpow_ofNat 2 1075]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem r_big (S : Setup X Y T H false) :
    Ab 6 (11 / 5 * eta) (qF Y T H false * cF false)
      (sqOth (val X) (val Y) / norm (val X) (val Y)) := by
  obtain ⟨hN, -, -⟩ := S.range
  have q := q_big S
  obtain ⟨c1, c2⟩ := cF_spec false
  have hc := cR_pos false
  have hlow : 1 ≤ norm (val X) (val Y) := by
    have h : 1 ≤ |val X| ∨ 1 ≤ |val Y| := S.ok
    exact h.elim (fun h => h.trans (abs_le_norm _ _)) (fun h => h.trans (abs_le_norm' _ _))
  have hv := (oth_le S).2
  have he := eta_pos
  have ec : cR false ≤ 1 / 2 ^ 60 := by unfold cR; norm_num
  have eta1 : eta ≤ 1 := by unfold eta; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ 664 := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℝ) ^ 664 * 8 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]; exact pow_big (by norm_num)
  have v0 : 0 ≤ sqOth (val X) (val Y) / norm (val X) (val Y) :=
    div_nonneg (sqOth_nonneg _ _) hN.le
  have e1 : sqOth (val X) (val Y) / (cR false * norm (val X) (val Y)) * cR false =
      sqOth (val X) (val Y) / norm (val X) (val Y) := by
    have := hc.ne'
    field_simp
  have e2 : eta / (cR false * norm (val X) (val Y)) * cR false = eta / norm (val X) (val Y) := by
    have := hc.ne'
    field_simp
  have e3 : eta / norm (val X) (val Y) ≤ eta := div_le_self he.le hlow
  have hz : |val (qF Y T H false) * cR false - sqOth (val X) (val Y) / norm (val X) (val Y)| ≤
      ((5 : ℕ) * U + 1 / 2 ^ 80) * (sqOth (val X) (val Y) / norm (val X) (val Y)) +
        eta * (1 + 1 / 2 ^ 30) := by
    have h := mul_le_mul_of_nonneg_right q.err hc.le
    rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, sub_mul, e1] at h
    have e4 : ((5 : ℕ) * U * (sqOth (val X) (val Y) / (cR false * norm (val X) (val Y))) +
        (eta / (cR false * norm (val X) (val Y)) * (1 + 1 / 2 ^ 40) + eta)) * cR false =
        (5 : ℕ) * U * (sqOth (val X) (val Y) / norm (val X) (val Y)) +
          eta / norm (val X) (val Y) * (1 + 1 / 2 ^ 40) + eta * cR false := by
      rw [← e1, ← e2]; ring
    rw [e4] at h
    have h5 := mul_le_mul_of_nonneg_left ec he.le
    linarith only [h, h5, e3, v0, he]
  have hb : |val (qF Y T H false) * val (cF false)| ≤ 2 ^ (1023 : ℤ) := by
    rw [c2]
    refine le_trans ?_ h3
    have hU : (5 : ℕ) * U ≤ 1 := by unfold U; norm_num
    have := mul_le_mul_of_nonneg_right hU v0
    obtain ⟨z1, z2⟩ := abs_le.1 hz
    generalize (2 : ℝ) ^ 664 = q at *
    rw [abs_le]
    constructor <;> linarith only [z1, z2, this, hv, h2, eta1, v0, he]
  have f := F64.mul_fin q.fin c1 hb
  have fv := F64.mul_val f
  rw [c2] at fv
  have r := Ab.round (n := 5) (by norm_num) (mul_nonneg he.le (by norm_num)) v0 hz ⟨f, fv⟩
  exact ⟨r.fin, r.nn, r.err.trans (by linarith only [he])⟩

/-- **`|y|/(2T|z|)`**, within `6U` and 1.1 times the least subnormal. -/
theorem rF_near (S : Setup X Y T H s) :
    Ab 6 (11 / 5 * eta) (rF Y T H s) (sqOth (val X) (val Y) / norm (val X) (val Y)) := by
  have key : ∀ w, Ab 6 (11 / 5 * eta) w (sqOth (val X) (val Y) / norm (val X) (val Y)) →
      Ab 6 (11 / 5 * eta) (abs64F w) (sqOth (val X) (val Y) / norm (val X) (val Y)) := fun w hw => by
    obtain ⟨a1, a2⟩ := abs64F_spec hw.fin
    refine ⟨a1, hw.nn, ?_⟩
    rw [a2]
    refine le_trans ?_ hw.err
    have hn := abs_abs_sub_abs_le (val w) (sqOth (val X) (val Y) / norm (val X) (val Y))
    rwa [abs_of_nonneg hw.nn] at hn
  cases s
  · exact key _ (r_big S)
  · have h := q_small S
    refine key _ ⟨h.fin, h.nn, h.err.trans ?_⟩
    have := mul_nonneg U_pos.le h.nn
    have he := eta_pos
    push_cast
    linarith only [this, he]

private theorem zero_div' {a b : Binary64} (ha : Fin64 a) (h0 : val a = 0) (hb : Fin64 b)
    (hb0 : val b ≠ 0) : Fin64 (a / b) ∧ val (a / b) = 0 := by
  have f := F64.div_fin ha hb hb0 (by rw [h0, zero_div, abs_zero]; positivity)
  refine ⟨f, (F64.div_val hb f).trans ?_⟩
  rw [h0, zero_div]; exact F64.roundAt_of_onGrid F64.onGrid_zero

private theorem zero_mul' {a b : Binary64} (ha : Fin64 a) (h0 : val a = 0) (hb : Fin64 b) :
    Fin64 (a * b) ∧ val (a * b) = 0 := by
  have f := F64.mul_fin ha hb (by rw [h0, zero_mul, abs_zero]; positivity)
  refine ⟨f, (F64.mul_val f).trans ?_⟩
  rw [h0, zero_mul]; exact F64.roundAt_of_onGrid F64.onGrid_zero

/-- For `y = 0` that part is `+0`. -/
theorem rF_zero (S : Setup X Y T H s) (h0 : val Y = 0) : rF Y T H s = zero64 := by
  obtain ⟨hN, -, -⟩ := S.range
  have hB := sqBig_pos S.nz
  have hc := cF_spec s
  have hd := dbl_near S
  have d0 := ((rel_pos hd (by unfold U; norm_num)).1.2 (add_pos hB hB)).ne'
  have H0 := ((rel_pos S.hH (by unfold U; norm_num)).1.2 (mul_pos (cR_pos s) hN)).ne'
  have a : Fin64 (if s then Y * cF s else Y) ∧ val (if s then Y * cF s else Y) = 0 := by
    cases s
    · exact ⟨S.hY, h0⟩
    · exact zero_mul' S.hY h0 hc.1
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := zero_div' a1 a2 hd.1 d0
  obtain ⟨q1, q2⟩ := zero_div' b1 b2 S.hH.1 H0
  have r : Fin64 (if s then qF Y T H s else qF Y T H s * cF s) ∧
      val (if s then qF Y T H s else qF Y T H s * cF s) = 0 := by
    cases s
    · exact zero_mul' q1 q2 hc.1
    · exact ⟨q1, q2⟩
  obtain ⟨z1, z2⟩ := abs64F_spec r.1
  exact (abs64F_pz _).zero z1 (by rw [z2, r.2, abs_zero])

end Mathri.Complex.Rsqrt
