/-
The formulas of the fast binary32 `digamma` (`Mathri.Special.Digamma.F32.P0.Ker`) over the reals:

* `psi_shift`: `ψ(b + 8) = ψ(b) + S(b)`, `S(b) = 1/b + … + 1/(b + 7)` as the quotient `sR`;
* `psi_ser8`: `ψ(z)` within `2^-36.6` of `log z - A(1/z)` from 8 on;
* `cot_near`: `π·cot(πv)` within `2^-37` of `(1 - 3v²)/(v(1 - v²)) - v·Q(v²)` for `|v| ≤ 1/2 + 2^-16`, as `ψ(1 - v) - ψ(v)`, by the Taylor
  polynomial of `ψ` at 2, whose coefficients are values of the Hurwitz zeta function.
-/
module

public import Mathri.Special.Digamma.Real
public import Mathri.Special.Digamma.F32.P0.KerPoly
import Mathri.Real.HzEncl
import FloatLib.Numerics.Enclosure.Special.Bernoulli

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Finset Mathri.Real Mathri.Special.Digamma

/-! ## The shift -/

/-- `S(b)`. -/
noncomputable def sR (b : ℝ) : ℝ :=
  (b + (b + 7)) * ((b * (b + 7) * 4 + 84) * (b * (b + 7) * (b * (b + 7))) + (b * (b + 7) * 504 + 720)) /
    (b * (b + 7) * (b * (b + 7) + 6) * ((b * (b + 7) + 10) * (b * (b + 7) + 12)))

theorem sR_eq {b : ℝ} (hb : 0 < b) :
    sR b = 1 / b + 1 / (b + 1) + 1 / (b + 2) + 1 / (b + 3) + 1 / (b + 4) + 1 / (b + 5) + 1 / (b + 6) + 1 / (b + 7) := by
  have e1 : b * (b + 7) + 6 = (b + 1) * (b + 6) := by ring
  have e2 : b * (b + 7) + 10 = (b + 2) * (b + 5) := by ring
  have e3 : b * (b + 7) + 12 = (b + 3) * (b + 4) := by ring
  unfold sR
  rw [e1, e2, e3]
  field_simp
  ring

theorem psi_shift {b : ℝ} (hb : 0 < b) : psi (b + 8) = psi b + sR b := by
  have r : ∀ n : ℝ, 0 ≤ n → psi (b + n + 1) = psi (b + n) + 1 / (b + n) := fun n hn =>
    psi_step (reg_pos (by linarith only [hb, hn]))
  have r0 := psi_step (reg_pos hb)
  have r1 := r 1 (by norm_num)
  have r2 := r 2 (by norm_num)
  have r3 := r 3 (by norm_num)
  have r4 := r 4 (by norm_num)
  have r5 := r 5 (by norm_num)
  have r6 := r 6 (by norm_num)
  have r7 := r 7 (by norm_num)
  rw [show b + 1 + 1 = b + 2 by ring] at r1
  rw [show b + 2 + 1 = b + 3 by ring] at r2
  rw [show b + 3 + 1 = b + 4 by ring] at r3
  rw [show b + 4 + 1 = b + 5 by ring] at r4
  rw [show b + 5 + 1 = b + 6 by ring] at r5
  rw [show b + 6 + 1 = b + 7 by ring] at r6
  rw [show b + 7 + 1 = b + 8 by ring] at r7
  rw [sR_eq hb]
  linarith only [r0, r1, r2, r3, r4, r5, r6, r7]

theorem sR_le {b : ℝ} (hb : 0 < b) : sR b ≤ 8 / b ∧ 1 / b ≤ sR b := by
  have k : ∀ n : ℝ, 0 ≤ n → 1 / (b + n) ≤ 1 / b ∧ 0 ≤ 1 / (b + n) := fun n hn =>
    ⟨one_div_le_one_div_of_le hb (by linarith only [hn]), by positivity⟩
  have e : 8 / b = 8 * (1 / b) := by ring
  rw [sR_eq hb, e]
  have k1 := k 1 (by norm_num); have k2 := k 2 (by norm_num); have k3 := k 3 (by norm_num); have k4 := k 4 (by norm_num)
  have k5 := k 5 (by norm_num); have k6 := k 6 (by norm_num); have k7 := k 7 (by norm_num)
  constructor
  · linarith only [k1.1, k2.1, k3.1, k4.1, k5.1, k6.1, k7.1]
  · linarith only [k1.2, k2.2, k3.2, k4.2, k5.2, k6.2, k7.2]

/-! ## The series -/

private theorem bern_val {j : ℕ} (hj : j < 13) (h1 : j ≠ 1) :
    (bernoulli j : ℝ) = ((FloatLib.Numerics.bernoulliTable 13).getD j 0 : ℚ) := by
  rw [FloatLib.Numerics.getD_bernoulliTable hj, bernoulli_eq_bernoulli'_of_ne_one h1]

private theorem bvals : (FloatLib.Numerics.bernoulliTable 13) =
    [1, 1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66, 0, -691 / 2730] := by
  decide +kernel

private theorem ser_eq (v : ℝ) :
    ∑ j ∈ range (2 * 6 - 1), (bernoulli (j + 2) : ℝ) / ((j : ℝ) + 2) / (1 / v) ^ (j + 2) =
      v ^ 2 / 12 - v ^ 4 / 120 + v ^ 6 / 252 - v ^ 8 / 240 + v ^ 10 / 132 - 691 / 32760 * v ^ 12 := by
  simp only [show 2 * 6 - 1 = 11 from rfl, sum_range_succ, sum_range_zero]
  rw [bern_val (j := 0 + 2) (by norm_num) (by norm_num), bern_val (j := 1 + 2) (by norm_num) (by norm_num),
    bern_val (j := 2 + 2) (by norm_num) (by norm_num), bern_val (j := 3 + 2) (by norm_num) (by norm_num),
    bern_val (j := 4 + 2) (by norm_num) (by norm_num), bern_val (j := 5 + 2) (by norm_num) (by norm_num),
    bern_val (j := 6 + 2) (by norm_num) (by norm_num), bern_val (j := 7 + 2) (by norm_num) (by norm_num),
    bern_val (j := 8 + 2) (by norm_num) (by norm_num), bern_val (j := 9 + 2) (by norm_num) (by norm_num),
    bern_val (j := 10 + 2) (by norm_num) (by norm_num), bvals]
  simp only [Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, one_div, inv_pow, div_inv_eq_mul]
  push_cast
  ring

/-- **The series.** -/
theorem psi_ser8 {z : ℝ} (hz : 8 ≤ z) : |psi z - (Real.log z - aP (1 / z))| ≤ 5 / 2 ^ 39 := by
  have z0 : 0 < z := by linarith only [hz]
  have h := FloatLib.Numerics.abs_digamma_sub_le z0 (k := 6) (by norm_num)
  rw [psi_eq (reg_pos z0)]
  have ez : z = 1 / (1 / z) := by rw [one_div_one_div]
  have hs := ser_eq (1 / z)
  rw [← ez] at hs
  rw [hs] at h
  have v0 : 0 < 1 / z := by positivity
  have v1 : 1 / z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hz
  have hpi : (6 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hr : 4 * ((2 * 6 - 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * 6) / z ^ (2 * 6) ≤ 1 / 2 ^ 39 := by
    have p1 : (6 : ℝ) ^ 12 ≤ (2 * Real.pi) ^ 12 := pow_le_pow_left₀ (by norm_num) hpi 12
    have p2 : (8 : ℝ) ^ 12 ≤ z ^ 12 := pow_le_pow_left₀ (by norm_num) hz 12
    rw [div_div, show 2 * 6 = 12 from rfl, show 12 - 1 = 11 from rfl, show Nat.factorial 11 = 39916800 from rfl]
    refine (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (mul_le_mul p1 p2 (by norm_num) (by positivity))).trans ?_
    norm_num
  have h' := h.trans hr
  rw [show 1 / (2 * z) = 1 / z / 2 by rw [div_div, mul_comm]] at h'
  generalize 1 / z = v at h' v0 v1 ⊢
  have q : ∀ n : ℕ, v ^ n ≤ (1 / 8) ^ n ∧ 0 ≤ v ^ n := fun n => ⟨pow_le_pow_left₀ v0.le v1 n, by positivity⟩
  have q2 := q 2; have q4 := q 4; have q6 := q 6; have q8 := q 8; have q10 := q 10; have q12 := q 12
  rw [show aP v = v / 2 + v ^ 2 * (6004799503160661 / 2 ^ 56) - v ^ 4 * (4803839602528529 / 2 ^ 59) +
    v ^ 6 * (285942833483841 / 2 ^ 56) - v ^ 8 * (4803839602528529 / 2 ^ 60) by unfold aP; ring]
  rw [abs_le] at h' ⊢
  norm_num at h' q2 q4 q6 q8 q10 q12 ⊢
  constructor
  · linarith only [h'.1, q2.1, q2.2, q4.1, q4.2, q6.1, q6.2, q8.1, q8.2, q10.1, q10.2, q12.1, q12.2]
  · linarith only [h'.2, q2.1, q2.2, q4.1, q4.2, q6.1, q6.2, q8.1, q8.2, q10.1, q10.2, q12.1, q12.2]

/-! ## The cotangent -/

/-- `2^100·ζ(k, 2)`. -/
private def zv : List (ℕ × ℤ) :=
  [(2, 817551056947787267211724465216), (4, 104357096626653137517343286062), (6, 21984942934382339285423535361), (8, 5168663031668433144739679707), (10, 1260773757750663854649705795), (12, 311951767009043597375319820), (14, 77641235170026837239729706), (16, 19372565312221051311271264), (18, 4838994098624224551155827), (20, 1209290544833792500556216)]

private theorem zv_ok : (zv.all fun p => hzNear 100 0 2 48 p.1 p.2 (2 ^ 36)) = true := by decide +kernel

private theorem hz2 {k : ℕ} {z : ℤ} (h : (k, z) ∈ zv) : |hz k 2 - z / 2 ^ 100| ≤ 1 / 2 ^ 64 := by
  have := hzNear_spec (List.all_eq_true.1 zv_ok _ h)
  norm_num at this ⊢
  exact this

/-- `ψ(2 - v) - ψ(2 + v)`. -/
private theorem psi2 {v : ℝ} (hv : |v| ≤ 1 / 2 + 1 / 2 ^ 16) : |psi (2 - v) - psi (2 + v) + v * qP (v * v)| ≤ 3 / 2 ^ 39 := by
  have a1 := abs_psi_expand_le (c := 2) (h := v) (r := 1 / 2 + 1 / 2 ^ 16) (by norm_num) hv (by norm_num) 18
  have a2 := abs_psi_expand_le (c := 2) (h := -v) (r := 1 / 2 + 1 / 2 ^ 16) (by norm_num) (by rwa [abs_neg]) (by norm_num) 18
  rw [abs_neg] at a2
  have hz20 : hz (18 + 2) 2 ≤ 1001 / 1000 / 2 ^ 20 := by
    have := (abs_le.1 (hz2 (k := 20) (z := 1209290544833792500556216) (by decide))).2
    norm_num at this ⊢; linarith only [this]
  have hz20' : 0 ≤ hz (18 + 2) 2 := tsum_nonneg fun m => by positivity
  have hR : |v| * ((1 / 2 + 1 / 2 ^ 16) ^ 18 * hz (18 + 2) 2 / (1 - (1 / 2 + 1 / 2 ^ 16) / 2)) ≤ 7 / 5 / 2 ^ 39 := by
    have : (1 / 2 + 1 / 2 ^ 16) ^ 18 * hz (18 + 2) 2 / (1 - (1 / 2 + 1 / 2 ^ 16) / 2) ≤
        (1 / 2 + 1 / 2 ^ 16) ^ 18 * (1001 / 1000 / 2 ^ 20) / (1 - (1 / 2 + 1 / 2 ^ 16) / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz20 (by positivity)) (by norm_num)
    refine (mul_le_mul hv this (by
      refine div_nonneg (mul_nonneg (by positivity) hz20') (by norm_num)) (by positivity)).trans ?_
    norm_num
  have c2 := hz2 (k := 2) (z := 817551056947787267211724465216) (by decide)
  have c4 := hz2 (k := 4) (z := 104357096626653137517343286062) (by decide)
  have c6 := hz2 (k := 6) (z := 21984942934382339285423535361) (by decide)
  have c8 := hz2 (k := 8) (z := 5168663031668433144739679707) (by decide)
  have c10 := hz2 (k := 10) (z := 1260773757750663854649705795) (by decide)
  have c12 := hz2 (k := 12) (z := 311951767009043597375319820) (by decide)
  have c14 := hz2 (k := 14) (z := 77641235170026837239729706) (by decide)
  have c16 := hz2 (k := 16) (z := 19372565312221051311271264) (by decide)
  have c18 := hz2 (k := 18) (z := 4838994098624224551155827) (by decide)
  have a1 := a1.trans hR
  have a2 := a2.trans hR
  have v1 : |v| ≤ 1 := hv.trans (by norm_num)
  have mono : ∀ {c q : ℝ} (n : ℕ), |c - q| ≤ 1 / 2 ^ 51 → |v ^ n * (c - q)| ≤ 1 / 2 ^ 51 := fun {c q} n h => by
    rw [abs_mul, abs_pow]
    have := mul_le_mul (pow_le_one₀ (n := n) (abs_nonneg v) v1) h (abs_nonneg _) (by norm_num)
    rwa [one_mul] at this
  have co : ∀ {c : ℝ} {z : ℤ} (q : ℝ), |c - z / 2 ^ 100| ≤ 1 / 2 ^ 64 → |(z : ℝ) / 2 ^ 99 - q| ≤ 1 / 2 ^ 52 → |2 * c - q| ≤ 1 / 2 ^ 51 := by
    intro c z q h1 h2
    rw [abs_le] at h1 h2 ⊢
    have e : (z : ℝ) / 2 ^ 99 = 2 * (z / 2 ^ 100) := by ring
    rw [e] at h2
    generalize (z : ℝ) / 2 ^ 100 = Z at h1 h2
    norm_num at h1 h2 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have nn : ∀ {a b : ℝ}, a ≤ b → -b ≤ a → |a| ≤ b := fun h1 h2 => abs_le.2 ⟨h2, h1⟩
  have m1 := mono 1 (co (2904524823136211 / 2 ^ 51) c2 (by rw [abs_le]; constructor <;> norm_num))
  have m3 := mono 3 (co (5932014154646659 / 2 ^ 55) c4 (by rw [abs_le]; constructor <;> norm_num))
  have m5 := mono 5 (co (1249699319850057 / 2 ^ 55) c6 (by rw [abs_le]; constructor <;> norm_num))
  have m7 := mono 7 (co (4700871642552041 / 2 ^ 59) c8 (by rw [abs_le]; constructor <;> norm_num))
  have m9 := mono 9 (co (573333526404287 / 2 ^ 58) c10 (by rw [abs_le]; constructor <;> norm_num))
  have m11 := mono 11 (co (2269747834427425 / 2 ^ 62) c12 (by rw [abs_le]; constructor <;> norm_num))
  have m13 := mono 13 (co (2259657344839851 / 2 ^ 64) c14 (by rw [abs_le]; constructor <;> norm_num))
  have m15 := mono 15 (co (4510526850871055 / 2 ^ 67) c16 (by rw [abs_le]; constructor <;> norm_num))
  have m17 := mono 17 (co (1126666110619955 / 2 ^ 67) c18 (by rw [abs_le]; constructor <;> norm_num))
  rw [show (2 : ℝ) + -v = 2 - v by ring] at a2
  have eS : ∑ j ∈ range 18, (-1 : ℝ) ^ j * hz (j + 2) 2 * (-v) ^ (j + 1) - ∑ j ∈ range 18, (-1 : ℝ) ^ j * hz (j + 2) 2 * v ^ (j + 1) =
      -(v ^ 1 * (2 * hz 2 2) + v ^ 3 * (2 * hz 4 2) + v ^ 5 * (2 * hz 6 2) + v ^ 7 * (2 * hz 8 2) + v ^ 9 * (2 * hz 10 2) +
        v ^ 11 * (2 * hz 12 2) + v ^ 13 * (2 * hz 14 2) + v ^ 15 * (2 * hz 16 2) + v ^ 17 * (2 * hz 18 2)) := by
    simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, zero_add]
    ring
  have eQ : v * qP (v * v) = v ^ 1 * (2904524823136211 / 2 ^ 51) + v ^ 3 * (5932014154646659 / 2 ^ 55) +
      v ^ 5 * (1249699319850057 / 2 ^ 55) + v ^ 7 * (4700871642552041 / 2 ^ 59) + v ^ 9 * (573333526404287 / 2 ^ 58) +
      v ^ 11 * (2269747834427425 / 2 ^ 62) + v ^ 13 * (2259657344839851 / 2 ^ 64) + v ^ 15 * (4510526850871055 / 2 ^ 67) +
      v ^ 17 * (1126666110619955 / 2 ^ 67) := by
    unfold qP; ring
  generalize ∑ j ∈ range 18, (-1 : ℝ) ^ j * hz (j + 2) 2 * (-v) ^ (j + 1) = SA at a2 eS
  generalize ∑ j ∈ range 18, (-1 : ℝ) ^ j * hz (j + 2) 2 * v ^ (j + 1) = SB at a1 eS
  rw [eQ]
  rw [mul_sub] at m1 m3 m5 m7 m9 m11 m13 m15 m17
  rw [abs_le] at *
  norm_num at a1 a2 m1 m3 m5 m7 m9 m11 m13 m15 m17 eS ⊢
  constructor
  · linarith only [a1.2, a2.1, eS, m1.2, m3.2, m5.2, m7.2, m9.2, m11.2, m13.2, m15.2, m17.2]
  · linarith only [a1.1, a2.2, eS, m1.1, m3.1, m5.1, m7.1, m9.1, m11.1, m13.1, m15.1, m17.1]

/-- **The cotangent**, as `ψ(1 - v) - ψ(v)`. -/
theorem cot_near {v : ℝ} (hv : |v| ≤ 1 / 2 + 1 / 2 ^ 16) (h0 : v ≠ 0) :
    |Real.pi * Real.tan (Real.pi * -v + Real.pi / 2) - ((1 - v * v * 3) / (v * (1 - v * v)) - v * qP (v * v))| ≤ 3 / 2 ^ 39 := by
  have hv' := abs_le.1 hv
  norm_num at hv'
  have nz : ∀ n : ℤ, v ≠ n := by
    rintro n rfl
    have n0 : n ≠ 0 := by rintro rfl; exact h0 Int.cast_zero
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
    norm_num at hv; linarith only [h1, hv]
  have hr := psi_neg nz
  have rg : ∀ x : ℝ, (∀ n : ℤ, x ≠ n) → Reg x := fun x h n hn => h (-(n : ℤ)) (by push_cast; exact hn)
  have s1 := psi_step (rg (-v) fun n hn => nz (-n) (by push_cast; linarith only [hn]))
  have s2 := psi_step (reg_pos (show 0 < 1 - v by linarith only [hv'.2]))
  have s3 := psi_step (reg_pos (show 0 < 1 + v by linarith only [hv'.1]))
  rw [show -v + 1 = 1 - v by ring] at s1
  rw [show 1 - v + 1 = 2 - v by ring] at s2
  rw [show 1 + v + 1 = 2 + v by ring] at s3
  have p2 := psi2 hv
  have n1 : 1 - v ≠ 0 := by linarith only [hv'.2]
  have n2 : 1 + v ≠ 0 := by linarith only [hv'.1]
  have eF : (1 - v * v * 3) / (v * (1 - v * v)) = 1 / v - 1 / (1 - v) + 1 / (1 + v) := by
    have n3 : 1 - v * v ≠ 0 := by rw [show 1 - v * v = (1 - v) * (1 + v) by ring]; exact mul_ne_zero n1 n2
    rw [show 1 - v * v = (1 - v) * (1 + v) by ring]
    field_simp; ring
  have eN : 1 / -v = -(1 / v) := by rw [one_div_neg_eq_neg_one_div]
  rw [eN] at s1
  rw [eF, show Real.pi * Real.tan (Real.pi * -v + Real.pi / 2) - (1 / v - 1 / (1 - v) + 1 / (1 + v) - v * qP (v * v)) =
    psi (2 - v) - psi (2 + v) + v * qP (v * v) by linarith only [hr, s1, s2, s3]]
  exact p2

end Mathri.Special.Digamma.F32.Fast
