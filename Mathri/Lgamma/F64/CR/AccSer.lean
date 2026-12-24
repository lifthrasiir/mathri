/-
The parts of Stirling's series of the accurate path of `lgamma` (`Mathri.Lgamma.stirV`):
`newt2_spec`, two Newton steps for `2^244/M` on integers, `abs_stir_sub_le`, the series
`S = Σ_{k<19} s_k y^-(2k+1)` in fixed point, and `stir_rem_le`, the remainder of Stirling's series
(`Mathri.Real.abs_stirEK_le`).
-/
module

public import Mathri.Lgamma.F64.CR.Acc
public import Mathri.Real.StirlingK
public import Mathri.Lgamma.F64.CR.AccHor
import Mathri.Lgamma.F64.CR.AccConsts

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Real

set_option exponentiation.threshold 2000

/-! ## Newton's step -/

/-- One Newton step on integers towards `t = 2^244/M`: from `|ρ - t| ≤ δ` with `δ ≤ t/2^40`, the
new value is within `δ²/t + M·δ/2^148 + 1`. -/
private theorem newt_spec {M ρ : ℕ} {t δ : ℝ} (hM0 : 1 ≤ M) (hM : M < 2 ^ 53)
    (ht : t = 2 ^ 244 / (M : ℝ)) (h : |(ρ : ℝ) - t| ≤ δ) (hδ : δ ≤ t / 2 ^ 40) :
    |(newt M ρ : ℝ) - t| ≤ δ ^ 2 / t + M * δ / 2 ^ 148 + 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMlt : (M : ℝ) < 2 ^ 53 := by exact_mod_cast hM
  have ht0 : 0 < t := by rw [ht]; positivity
  have hMt : (M : ℝ) * t = 2 ^ 244 := by rw [ht]; field_simp
  have ht191 : (2 : ℝ) ^ 191 ≤ t := by
    rw [ht, le_div_iff₀ hM']
    have := mul_le_mul_of_nonneg_left hMlt.le (by positivity : (0 : ℝ) ≤ 2 ^ 191)
    rw [show (2 : ℝ) ^ 244 = 2 ^ 191 * 2 ^ 53 by rw [← pow_add]]
    exact this
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h
  unfold newt
  dsimp only
  set e : ℤ := 2 ^ 244 - (M * ρ : ℕ) with he
  set q : ℕ := ρ / 2 ^ 96 with hq
  set d : ℤ := ((q : ℤ) * e).tdiv (2 ^ 148) with hd
  have her : (e : ℝ) = M * (t - ρ) := by
    rw [he, mul_sub, hMt]; push_cast; ring
  have heb : |(e : ℝ)| ≤ M * δ := by
    rw [her, abs_mul, abs_of_nonneg hM'.le, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h hM'.le
  have hdiv : |(d : ℝ) - (q : ℝ) * e / 2 ^ 148| ≤ 1 := by
    have h1 := Int.tmod_add_mul_tdiv ((q : ℤ) * e) (2 ^ 148)
    have h2 : |((q : ℤ) * e).tmod (2 ^ 148)| ≤ 2 ^ 148 := by
      have hlt : (((q : ℤ) * e).tmod (2 ^ 148)).natAbs < 2 ^ 148 := by
        rw [Int.natAbs_tmod]
        exact Nat.mod_lt _ (by positivity)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hlt.le
    set m := ((q : ℤ) * e).tmod (2 ^ 148)
    have h3 : |(m : ℝ)| ≤ 2 ^ 148 := by exact_mod_cast h2
    have h4 : (m : ℝ) + 2 ^ 148 * (d : ℝ) = (q : ℝ) * e := by exact_mod_cast h1
    have e1 : (d : ℝ) - (q : ℝ) * e / 2 ^ 148 = -((m : ℝ) / 2 ^ 148) := by
      rw [← h4]; field_simp; ring
    rw [e1, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 148),
      div_le_one (by positivity)]
    exact h3
  have hqb : |(q : ℝ) * 2 ^ 96 - ρ| ≤ 2 ^ 96 := by
    have h1 : q * 2 ^ 96 ≤ ρ := by rw [hq]; exact Nat.div_mul_le_self _ _
    have h2 : ρ < q * 2 ^ 96 + 2 ^ 96 := by rw [hq]; omega
    have c1 : (q : ℝ) * 2 ^ 96 ≤ ρ := by exact_mod_cast h1
    have c2 : (ρ : ℝ) < q * 2 ^ 96 + 2 ^ 96 := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith only [c1, c2]
  have hsplit : ((ρ : ℝ) + d) - t =
      -((t - ρ) ^ 2 / t) + (((q : ℝ) * 2 ^ 96 - ρ) * e / 2 ^ 244 +
        ((d : ℝ) - (q : ℝ) * e / 2 ^ 148)) := by
    rw [her]
    have : (2 : ℝ) ^ 244 = M * t := hMt.symm
    rw [show (2 : ℝ) ^ 148 = 2 ^ 244 / 2 ^ 96 by norm_num, this]
    field_simp
    ring
  have b1 : |(t - ρ) ^ 2 / t| ≤ δ ^ 2 / t := by
    rw [abs_of_nonneg (by positivity)]
    have : (t - ρ) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    exact div_le_div_of_nonneg_right this ht0.le
  have b2 : |((q : ℝ) * 2 ^ 96 - ρ) * e / 2 ^ 244| ≤ M * δ / 2 ^ 148 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 244)]
    have := mul_le_mul hqb heb (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 2 ^ 96)
    refine (div_le_div_of_nonneg_right this (by positivity)).trans_eq ?_
    rw [show (2 : ℝ) ^ 244 = 2 ^ 96 * 2 ^ 148 by rw [← pow_add]]
    field_simp
  have hb : |((ρ : ℝ) + d) - t| ≤ δ ^ 2 / t + M * δ / 2 ^ 148 + 1 := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have := abs_add_le (((q : ℝ) * 2 ^ 96 - ρ) * e / 2 ^ 244) ((d : ℝ) - (q : ℝ) * e / 2 ^ 148)
    linarith only [this, b1, b2, hdiv]
  have hnn : (0 : ℤ) ≤ (ρ : ℤ) + d := by
    have hbnd : δ ^ 2 / t + M * δ / 2 ^ 148 + 1 < t := by
      have h1 : δ ^ 2 / t ≤ t / 2 ^ 80 := by
        rw [div_le_iff₀ ht0]
        have := pow_le_pow_left₀ hδ0 hδ 2
        refine this.trans_eq ?_
        ring
      have h2 : M * δ / 2 ^ 148 ≤ t / 2 ^ 135 := by
        have := mul_le_mul hMlt.le hδ hδ0 (by positivity)
        refine (div_le_div_of_nonneg_right this (by positivity)).trans_eq ?_
        rw [show (2 : ℝ) ^ 148 = 2 ^ 53 * 2 ^ 95 by rw [← pow_add]]
        ring
      have h3 : (4 : ℝ) ≤ t := le_trans (by norm_num) ht191
      linarith only [h1, h2, h3]
    have : (0 : ℝ) ≤ (ρ : ℝ) + d := by
      have := (abs_le.1 hb).1
      linarith only [this, hbnd]
    exact_mod_cast this
  have hz : ((((ρ : ℤ) + d).toNat : ℕ) : ℝ) = (ρ : ℝ) + d := by
    have h1 : ((((ρ : ℤ) + d).toNat : ℕ) : ℤ) = (ρ : ℤ) + d := Int.toNat_of_nonneg hnn
    exact_mod_cast h1
  rw [hz]
  exact hb

/-- Two Newton steps from a relative error `2^-50`. -/
theorem newt2_spec {M ρ₀ : ℕ} {t : ℝ} (hM0 : 1 ≤ M) (hM : M < 2 ^ 53)
    (ht : t = 2 ^ 244 / (M : ℝ)) (h : |(ρ₀ : ℝ) - t| ≤ t / 2 ^ 50) :
    |(newt M (newt M ρ₀) : ℝ) - t| ≤ t / 2 ^ 190 + 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMlt : (M : ℝ) < 2 ^ 53 := by exact_mod_cast hM
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht191 : (2 : ℝ) ^ 191 ≤ t := by
    rw [ht, le_div_iff₀ hM']
    have := mul_le_mul_of_nonneg_left hMlt.le (by positivity : (0 : ℝ) ≤ 2 ^ 191)
    rw [show (2 : ℝ) ^ 244 = 2 ^ 191 * 2 ^ 53 by rw [← pow_add]]
    exact this
  have h1 := newt_spec hM0 hM ht h (by
    have : t / 2 ^ 50 ≤ t / 2 ^ 40 := by
      exact div_le_div_of_nonneg_left ht0.le (by positivity) (by norm_num)
    exact this)
  have h1' : |(newt M ρ₀ : ℝ) - t| ≤ t / 2 ^ 99 := by
    refine h1.trans ?_
    have a : (t / 2 ^ 50) ^ 2 / t = t / 2 ^ 100 := by field_simp
    have b : M * (t / 2 ^ 50) / 2 ^ 148 ≤ t / 2 ^ 145 := by
      have := mul_le_mul_of_nonneg_right hMlt.le (by positivity : (0 : ℝ) ≤ t / 2 ^ 50)
      refine (div_le_div_of_nonneg_right this (by positivity)).trans_eq ?_
      rw [show (2 : ℝ) ^ 145 = 2 ^ 50 * 2 ^ 148 / 2 ^ 53 by norm_num]
      field_simp
    have c : (1 : ℝ) ≤ t / 2 ^ 191 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact ht191
    rw [a]
    linarith only [b, c, ht0]
  have h2 := newt_spec hM0 hM ht h1' (by
    exact div_le_div_of_nonneg_left ht0.le (by positivity) (by norm_num))
  refine h2.trans ?_
  have a : (t / 2 ^ 99) ^ 2 / t = t / 2 ^ 198 := by field_simp
  have b : M * (t / 2 ^ 99) / 2 ^ 148 ≤ t / 2 ^ 194 := by
    have := mul_le_mul_of_nonneg_right hMlt.le (by positivity : (0 : ℝ) ≤ t / 2 ^ 99)
    refine (div_le_div_of_nonneg_right this (by positivity)).trans_eq ?_
    rw [show (2 : ℝ) ^ 194 = 2 ^ 99 * 2 ^ 148 / 2 ^ 53 by norm_num]
    field_simp
  rw [a]
  linarith only [b, ht0]

/-! ## The series -/

private theorem hErr_small {R : ℝ} (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) : ∀ n, hErr R n ≤ 2
  | 0 => by simp [hErr]
  | 1 => by simp [hErr]
  | n + 2 => by
      have ih := hErr_small hR hR2 (n + 1)
      have h0 := hErr_nonneg hR (n + 1)
      have h1 := mul_le_mul_of_nonneg_right hR2 h0
      simp only [hErr]
      linarith only [ih, h1]

private theorem pv_eq_sum : ∀ (p : List ℚ) (x : ℝ),
    pv p x = ∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * x ^ i
  | [], x => by simp
  | c :: cs, x => by
      rw [pv_cons, pv_eq_sum cs x, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ,
        Finset.mul_sum]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

private theorem stir_bnd :
    decide ((∑ i ∈ Finset.range 19,
        ((F64.CR.AccData.stir.getD i 0).natAbs + 1) * i * 1000 ^ (19 - i)) ≤ 2 ^ 192 * 1000 ^ 18) =
      true ∧
    decide ((∑ i ∈ Finset.range 19,
        ((F64.CR.AccData.stir.getD i 0).natAbs + 1) * 1000 ^ (18 - i)) ≤ 2 ^ 191 * 1000 ^ 18) =
      true := by
  decide +kernel

private theorem stirA_abs {i : ℕ} (hi : i < 19) :
    |stirA i| ≤ (((F64.CR.AccData.stir.getD i 0).natAbs : ℝ) + 1) / 2 ^ 192 := by
  have h := accStir_err hi
  rw [le_div_iff₀ (by positivity)]
  have e : (((F64.CR.AccData.stir.getD i 0).natAbs : ℕ) : ℝ) =
      |(F64.CR.AccData.stir.getD i 0 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  have h2 := abs_sub_abs_le_abs_sub (stirA i * 2 ^ 192) (F64.CR.AccData.stir.getD i 0 : ℝ)
  rw [abs_sub_comm] at h
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)] at h2
  linarith only [h, h2]

private theorem sum_A1 :
    ∑ i ∈ Finset.range 19, |stirA i| * i * (1 / 1000) ^ (i - 1) ≤ 1 := by
  have h := stir_bnd.1
  rw [decide_eq_true_eq] at h
  have h' : (∑ i ∈ Finset.range 19,
      (((F64.CR.AccData.stir.getD i 0).natAbs : ℝ) + 1) * i * 1000 ^ (19 - i)) ≤
      2 ^ 192 * 1000 ^ 18 := by exact_mod_cast h
  have e : ∀ i ∈ Finset.range 19,
      |stirA i| * i * (1 / 1000) ^ (i - 1) ≤
        (((F64.CR.AccData.stir.getD i 0).natAbs : ℝ) + 1) * i * 1000 ^ (19 - i) /
          (2 ^ 192 * 1000 ^ 18) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp
    have h1 := stirA_abs hi
    have h2 : (1 / 1000 : ℝ) ^ (i - 1) = 1000 ^ (19 - i) / 1000 ^ 18 := by
      rw [one_div, inv_pow, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity),
        one_mul, ← pow_add, show 19 - i + (i - 1) = 18 by omega]
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ i * (1000 ^ (19 - i) / 1000 ^ 18))
    rw [← mul_assoc] at h3
    refine h3.trans_eq ?_
    ring
  refine (Finset.sum_le_sum e).trans ?_
  rw [← Finset.sum_div, div_le_one (by positivity)]
  exact h'

private theorem sum_A0 : ∑ i ∈ Finset.range 19, |stirA i| * (1 / 1000) ^ i ≤ 1 / 2 := by
  have h := stir_bnd.2
  rw [decide_eq_true_eq] at h
  have h' : (∑ i ∈ Finset.range 19,
      (((F64.CR.AccData.stir.getD i 0).natAbs : ℝ) + 1) * 1000 ^ (18 - i)) ≤
      2 ^ 191 * 1000 ^ 18 := by exact_mod_cast h
  have e : ∀ i ∈ Finset.range 19, |stirA i| * (1 / 1000) ^ i ≤
      (((F64.CR.AccData.stir.getD i 0).natAbs : ℝ) + 1) * 1000 ^ (18 - i) /
        (2 ^ 192 * 1000 ^ 18) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h2 : (1 / 1000 : ℝ) ^ i = 1000 ^ (18 - i) / 1000 ^ 18 := by
      rw [one_div, inv_pow, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity),
        one_mul, ← pow_add, show 18 - i + i = 18 by omega]
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right (stirA_abs hi)
      (by positivity : (0 : ℝ) ≤ 1000 ^ (18 - i) / 1000 ^ 18)
    refine h3.trans_eq ?_
    ring
  refine (Finset.sum_le_sum e).trans ?_
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  refine h'.trans_eq ?_
  rw [show (2 : ℝ) ^ 192 = 2 * 2 ^ 191 by rw [← pow_succ']]
  ring

private theorem abs_pow_sub_le {a b : ℝ} (ha : |a| ≤ 1 / 1000) (hb : |b| ≤ 1 / 1000) (n : ℕ) :
    |a ^ n - b ^ n| ≤ n * (1 / 1000) ^ (n - 1) * |a - b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have h1 := mul_le_mul ha ih (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 1 / 1000)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb n) (abs_nonneg (a - b))
    have h3 : (1 / 1000 : ℝ) * (n * (1 / 1000) ^ (n - 1) * |a - b|) =
        n * (1 / 1000) ^ n * |a - b| := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      have : (1 / 1000 : ℝ) ^ n = 1 / 1000 * (1 / 1000) ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      rw [this]; ring
    rw [h3] at h1
    push_cast
    linarith only [h1, h2]

/-- The series on `b` near `w = y^-2` in fixed point. -/
theorem abs_horner_sub_le {b w : ℝ} (hb : |b| ≤ 1 / 1000) (hw : |w| ≤ 1 / 1000) :
    |pv (fixP F64.CR.AccData.stir) b - ∑ i ∈ Finset.range 19, stirA i * w ^ i| ≤
      1 / 2 ^ 191 + |b - w| ∧
    |∑ i ∈ Finset.range 19, stirA i * w ^ i| ≤ 1 / 2 := by
  have hmap : fixP F64.CR.AccData.stir =
      F64.CR.AccData.stir.map fun a : ℤ => (a : ℚ) / 2 ^ 192 := by
    have h : ∀ l : List ℤ, fixP l = l.map fun a : ℤ => (a : ℚ) / 2 ^ 192 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simpa [fixP] using ih
    exact h _
  have hlen : (fixP F64.CR.AccData.stir).length = 19 := by
    rw [hmap, List.length_map, stir_length]
  have hc : ∀ i < 19, ((fixP F64.CR.AccData.stir).getD i 0 : ℝ) =
      (F64.CR.AccData.stir.getD i 0 : ℝ) / 2 ^ 192 := by
    intro i hi
    have e : (fixP F64.CR.AccData.stir).getD i 0 =
        (F64.CR.AccData.stir.getD i 0 : ℚ) / 2 ^ 192 := by
      rw [hmap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [stir_length]; exact hi)]
      rfl
    rw [e]; push_cast; ring
  constructor
  · rw [pv_eq_sum, hlen, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range 19,
        |((fixP F64.CR.AccData.stir).getD i 0 : ℝ) * b ^ i - stirA i * w ^ i| ≤
          1 / 2 ^ 192 * (1 / 1000) ^ i + |stirA i| * i * (1 / 1000) ^ (i - 1) * |b - w| := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [hc i hi]
      have e : (F64.CR.AccData.stir.getD i 0 : ℝ) / 2 ^ 192 * b ^ i - stirA i * w ^ i =
          ((F64.CR.AccData.stir.getD i 0 : ℝ) - stirA i * 2 ^ 192) / 2 ^ 192 * b ^ i +
            stirA i * (b ^ i - w ^ i) := by
        field_simp
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192), abs_pow]
      have h1 := mul_le_mul (div_le_div_of_nonneg_right (accStir_err hi)
        (by positivity : (0 : ℝ) ≤ 2 ^ 192)) (pow_le_pow_left₀ (abs_nonneg _) hb i)
        (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (abs_pow_sub_le hb hw i) (abs_nonneg (stirA i))
      refine (add_le_add h1 h2).trans_eq ?_
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have g : ∑ i ∈ Finset.range 19, (1 / 1000 : ℝ) ^ i ≤ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    have h1 := mul_le_mul_of_nonneg_left g (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 192)
    have h2 := mul_le_mul_of_nonneg_right sum_A1 (abs_nonneg (b - w))
    rw [one_mul] at h2
    refine (add_le_add h1 h2).trans_eq ?_
    rw [show (2 : ℝ) ^ 192 = 2 * 2 ^ 191 by rw [← pow_succ']]
    ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans sum_A0)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw i) (abs_nonneg _)

/-- The series of the program: `r ≈ 2^192/y` within `2`, `y ≥ 32`. -/
theorem abs_stir_sub_le {r : ℤ} {y : ℝ} (hy : 32 ≤ y) (hr : |(r : ℝ) - 2 ^ 192 / y| ≤ 2) :
    |((fmul r (fhor (fmul r r) F64.CR.AccData.stir) : ℤ) : ℝ) - 2 ^ 192 * stirCorrK 19 y| ≤ 16 := by
  have hy0 : (0 : ℝ) < y := by linarith only [hy]
  set v : ℝ := 1 / y with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 / 32 := by
    rw [hv]; exact one_div_le_one_div_of_le (by norm_num) hy
  set a : ℝ := (r : ℝ) / 2 ^ 192 with ha
  have hav : |a - v| ≤ 1 / 2 ^ 191 := by
    have e : a - v = ((r : ℝ) - 2 ^ 192 / y) / 2 ^ 192 := by
      rw [ha, hv]; field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192),
      div_le_iff₀ (by positivity)]
    refine hr.trans_eq ?_
    norm_num
  have ha1 : |a| ≤ 1 / 31 := by
    have h1 := abs_sub_abs_le_abs_sub a v
    rw [abs_of_nonneg hv0] at h1
    have h2 : (1 : ℝ) / 2 ^ 191 ≤ 1 / 1000 := by norm_num
    linarith only [h1, h2, hav, hv1]
  set u := fmul r r with hu
  set b : ℝ := (u : ℝ) / 2 ^ 192 with hb
  have hbr : |b - a ^ 2| ≤ 1 / 2 ^ 192 := by
    have h := abs_fmul_sub_le r r
    have e : b - a ^ 2 = ((u : ℝ) - (r : ℝ) * r / 2 ^ 192) / 2 ^ 192 := by
      rw [hb, ha]; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hw : |v ^ 2| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ hv0 hv1 2
    exact this.trans (by norm_num)
  have haw : |a ^ 2 - v ^ 2| ≤ 1 / 2 ^ 194 := by
    have e : a ^ 2 - v ^ 2 = (a - v) * (a + v) := by ring
    rw [e, abs_mul]
    have h1 : |a + v| ≤ 1 / 8 := by
      have h2 := abs_add_le a v
      rw [abs_of_nonneg hv0] at h2
      linarith only [h2, ha1, hv1]
    refine (mul_le_mul hav h1 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show (2 : ℝ) ^ 194 = 2 ^ 191 * 8 by norm_num]
    ring
  have hbw : |b - v ^ 2| ≤ 1 / 2 ^ 191 := by
    have h := abs_sub_le b (a ^ 2) (v ^ 2)
    have e : (1 : ℝ) / 2 ^ 192 + 1 / 2 ^ 194 ≤ 1 / 2 ^ 191 := by norm_num
    linarith only [h, hbr, haw, e]
  have hb1 : |b| ≤ 1 / 1000 := by
    have h1 := abs_sub_abs_le_abs_sub b (a ^ 2)
    have h2 : |a ^ 2| ≤ 1 / 961 := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) ha1 2).trans (by norm_num)
    have h3 : |a ^ 2| ≤ 1 / 1000 - 1 / 2 ^ 191 := by
      have h4 : |a| ≤ 1 / 32 + 1 / 2 ^ 191 := by
        have h5 := abs_sub_abs_le_abs_sub a v
        rw [abs_of_nonneg hv0] at h5
        linarith only [h5, hav, hv1]
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) h4 2).trans (by norm_num)
    have h6 : (1 : ℝ) / 2 ^ 192 ≤ 1 / 2 ^ 191 := by norm_num
    linarith only [h1, h3, h6, hbr]
  have hz : |(u : ℝ) / 2 ^ 192| ≤ 1 / 1000 := hb1
  have hH := fhor_err (R := 1 / 1000) hz F64.CR.AccData.stir
  have hE := hErr_small (R := 1 / 1000) (by norm_num) (by norm_num) F64.CR.AccData.stir.length
  set H := fhor u F64.CR.AccData.stir with hHd
  set h' : ℝ := (H : ℝ) / 2 ^ 192 with hh
  set P := pv (fixP F64.CR.AccData.stir) b with hP
  set Q := ∑ i ∈ Finset.range 19, stirA i * (v ^ 2) ^ i with hQ
  obtain ⟨hPQ, hQ1⟩ := abs_horner_sub_le hb1 hw
  have hhP : |h' - P| ≤ 2 / 2 ^ 192 := by
    have e : h' - P = ((H : ℝ) - 2 ^ 192 * P) / 2 ^ 192 := by
      rw [hh]; field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
    exact div_le_div_of_nonneg_right (hH.trans hE) (by positivity)
  have hhQ : |h' - Q| ≤ 1 / 2 ^ 189 := by
    have h1 := abs_sub_le h' P Q
    have e : (2 : ℝ) / 2 ^ 192 + (1 / 2 ^ 191 + 1 / 2 ^ 191) ≤ 1 / 2 ^ 189 := by norm_num
    linarith only [h1, hhP, hPQ, hbw, e]
  have hh1 : |h'| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub h' Q
    have h2 : (1 : ℝ) / 2 ^ 189 ≤ 1 / 2 := by norm_num
    linarith only [h1, h2, hhQ, hQ1]
  have hC : stirCorrK 19 y = v * Q := by
    unfold stirCorrK
    rw [hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv, ← pow_mul, pow_succ, one_div, inv_pow, div_eq_mul_inv, mul_inv]
    ring
  set S := fmul r H with hS
  have hSr := abs_fmul_sub_le r H
  have h1 : |(S : ℝ) / 2 ^ 192 - a * h'| ≤ 1 / 2 ^ 192 := by
    have e : (S : ℝ) / 2 ^ 192 - a * h' = ((S : ℝ) - (r : ℝ) * H / 2 ^ 192) / 2 ^ 192 := by
      rw [ha, hh]; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
    exact div_le_div_of_nonneg_right hSr (by positivity)
  have h2 : |a * h' - v * Q| ≤ 1 / 2 ^ 190 := by
    have e : a * h' - v * Q = (a - v) * h' + v * (h' - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hv0]
    have i1 := mul_le_mul hav hh1 (abs_nonneg _) (by positivity)
    have i2 := mul_le_mul hv1 hhQ (abs_nonneg _) (by norm_num)
    have i3 : (1 : ℝ) / 2 ^ 191 * 1 + 1 / 32 * (1 / 2 ^ 189) ≤ 1 / 2 ^ 190 := by norm_num
    linarith only [i1, i2, i3]
  have h3 : |(S : ℝ) / 2 ^ 192 - v * Q| ≤ 16 / 2 ^ 192 := by
    have i1 := abs_sub_le ((S : ℝ) / 2 ^ 192) (a * h') (v * Q)
    have i2 : (1 : ℝ) / 2 ^ 192 + 1 / 2 ^ 190 ≤ 16 / 2 ^ 192 := by norm_num
    linarith only [i1, i2, h1, h2]
  have e : (S : ℝ) - 2 ^ 192 * stirCorrK 19 y = ((S : ℝ) / 2 ^ 192 - v * Q) * 2 ^ 192 := by
    rw [hC]; field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 192)]
  exact (le_div_iff₀ (by positivity)).1 h3

/-- Stirling's remainder after `19` terms is at most `2^-140` from `32` on. -/
theorem stir_rem_le {y : ℝ} (hy : 32 ≤ y) : |stirEK 19 y| ≤ 1 / 2 ^ 140 := by
  have hy0 : (0 : ℝ) < y := by linarith only [hy]
  refine (abs_stirEK_le (K := 19) (by norm_num) hy0).trans ?_
  have hD : stirDK 19 ≤ 4 * ((37).factorial : ℝ) / 6 ^ 38 := by
    unfold stirDK
    have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by norm_num) h6 38)
  have hD0 : 0 ≤ stirDK 19 := by unfold stirDK; positivity
  have hp : (32 : ℝ) ^ 37 ≤ y ^ 37 := pow_le_pow_left₀ (by norm_num) hy 37
  have h1 : ((2 * 19 - 1 : ℕ) : ℝ) = 37 := by norm_num
  rw [h1, show 2 * 19 - 1 = 37 by rfl]
  refine (div_le_div₀ (by positivity) hD (by positivity)
    (mul_le_mul_of_nonneg_left hp (by norm_num))).trans ?_
  norm_num [Nat.factorial]

/-- The word `r ≈ 2^192/y` from Newton's `ρ`. -/
theorem stir_r_le {M ρ : ℕ} {E : ℤ} {t y : ℝ} (hM0 : 1 ≤ M) (hyd : y = M * 2 ^ E)
    (hy : 32 ≤ y) (ht : t = 2 ^ 244 / (M : ℝ)) (hρ2 : |(ρ : ℝ) - t| ≤ t / 2 ^ 190 + 1)
    (hE47 : -47 ≤ E) :
    |(((if E + 52 < 256 then ((ρ / 2 ^ (E + 52).toNat : ℕ) : ℤ) else 0 : ℤ)) : ℝ) -
        2 ^ 192 / y| ≤ 2 := by
  have hy0 : (0 : ℝ) < y := by linarith only [hy]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hy192 : (2 : ℝ) ^ 192 / y ≤ 2 ^ 187 := by
    rw [div_le_iff₀ hy0]
    have := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 ^ 187)
    rw [show (2 : ℝ) ^ 192 = 2 ^ 187 * 32 by norm_num]
    exact this
  by_cases h : E + 52 < 256
  · rw [ite_eq_left h]
    set k := (E + 52).toNat with hk
    have hkE : ((k : ℕ) : ℤ) = E + 52 := Int.toNat_of_nonneg (by omega)
    have hk5 : 5 ≤ k := by omega
    have h2k : (2 : ℝ) ^ k = 2 ^ E * 2 ^ 52 := by
      rw [← zpow_natCast, hkE, zpow_add₀ (by norm_num)]; norm_num
    have htk : t / 2 ^ k = 2 ^ 192 / y := by
      rw [ht, hyd, h2k, show (2 : ℝ) ^ 244 = 2 ^ 192 * 2 ^ 52 by rw [← pow_add],
        div_div, show (M : ℝ) * (2 ^ E * 2 ^ 52) = (M * 2 ^ E) * 2 ^ 52 by ring]
      exact mul_div_mul_right _ _ (by positivity)
    have hfl : |((ρ / 2 ^ k : ℕ) : ℝ) - (ρ : ℝ) / 2 ^ k| ≤ 1 := by
      have h1 : ρ / 2 ^ k * 2 ^ k ≤ ρ := Nat.div_mul_le_self _ _
      have h2 : ρ < ρ / 2 ^ k * 2 ^ k + 2 ^ k := Nat.lt_div_mul_add (by positivity)
      have c1 : ((ρ / 2 ^ k : ℕ) : ℝ) * 2 ^ k ≤ ρ := by exact_mod_cast h1
      have c2 : (ρ : ℝ) < ((ρ / 2 ^ k : ℕ) : ℝ) * 2 ^ k + 2 ^ k := by exact_mod_cast h2
      have d1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).2 c1
      have d2 : (ρ : ℝ) / 2 ^ k < ((ρ / 2 ^ k : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity), add_mul, one_mul]; exact c2
      rw [abs_le]; constructor <;> linarith only [d1, d2]
    have hk32 : (32 : ℝ) ≤ 2 ^ k := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk5
      exact le_trans (by norm_num) this
    have hmid : |(ρ : ℝ) / 2 ^ k - t / 2 ^ k| ≤ 1 / 2 := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k),
        div_le_iff₀ (by positivity)]
      have h1 : t / 2 ^ 190 + 1 ≤ 1 / 2 * 2 ^ k := by
        rcases Nat.lt_or_ge k 6 with h6 | h6
        · have h5 : k = 5 := by omega
          have hyt : t / 2 ^ 190 = 4 * 2 ^ k / y := by
            have h8 : t = 2 ^ 192 / y * 2 ^ k := by
              rw [← htk]; field_simp
            rw [h8]; field_simp; norm_num
          rw [hyt, h5]
          have h9 : (4 : ℝ) * 2 ^ 5 / y ≤ 4 := by
            rw [div_le_iff₀ hy0]
            have h10 : (4 : ℝ) * 2 ^ 5 = 4 * 32 := by norm_num
            linarith only [hy, h10]
          have h11 : (1 : ℝ) / 2 * 2 ^ 5 = 16 := by norm_num
          linarith only [h9, h11]
        · have h7 : (64 : ℝ) ≤ 2 ^ k := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h6
            exact le_trans (by norm_num) this
          have h8 : t / 2 ^ 190 = 4 * 2 ^ k / y := by
            have h9 : t = 2 ^ 192 / y * 2 ^ k := by
              rw [← htk]; field_simp
            rw [h9]; field_simp; norm_num
          have h10 : (4 : ℝ) * 2 ^ k / y ≤ 2 ^ k / 8 := by
            rw [div_le_iff₀ hy0]
            have := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 ^ k / 8)
            have h12 : (2 : ℝ) ^ k / 8 * 32 = 4 * 2 ^ k := by ring
            linarith only [this, h12]
          rw [h8]
          linarith only [h10, h7]
      exact hρ2.trans h1
    have e := abs_sub_le ((ρ / 2 ^ k : ℕ) : ℝ) ((ρ : ℝ) / 2 ^ k) (t / 2 ^ k)
    rw [htk] at e hmid
    rw [show (((ρ / 2 ^ k : ℕ) : ℤ) : ℝ) = ((ρ / 2 ^ k : ℕ) : ℝ) from Int.cast_natCast _]
    linarith only [e, hmid, hfl]
  · rw [ite_eq_right h]
    have h204 : (2 : ℝ) ^ 192 ≤ y := by
      have h1 : (2 : ℝ) ^ (204 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
      have h3 := mul_le_mul h2 h1 (by positivity) hM'.le
      rw [one_mul] at h3
      rw [hyd]
      refine le_trans ?_ h3
      norm_num
    have h5 : (2 : ℝ) ^ 192 / y ≤ 1 := by rw [div_le_one hy0]; exact h204
    have h6 : 0 ≤ (2 : ℝ) ^ 192 / y := by positivity
    rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg h6]
    linarith only [h5]

/-- The corrections are at most `1` from `32` on. -/
theorem abs_stirCorr_le {y : ℝ} (hy : 32 ≤ y) : |stirCorrK 19 y| ≤ 1 := by
  have hy0 : (0 : ℝ) < y := by linarith only [hy]
  have hv : |(1 / y) ^ 2| ≤ 1 / 1000 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / y)
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) hy) 2
    exact this.trans (by norm_num)
  have hQ := (abs_horner_sub_le (b := 0) (w := (1 / y) ^ 2) (by norm_num) hv).2
  have hCQ : stirCorrK 19 y = 1 / y * ∑ i ∈ Finset.range 19, stirA i * ((1 / y) ^ 2) ^ i := by
    unfold stirCorrK
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, pow_succ, one_div, inv_pow, div_eq_mul_inv, mul_inv]
    ring
  rw [hCQ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / y)]
  have h5 : 1 / y ≤ 1 := by
    rw [div_le_one hy0]; linarith only [hy]
  have := mul_le_mul h5 hQ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  linarith only [this]

end Mathri.Lgamma
