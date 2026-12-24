/-
The fifteen terms of Stirling's series of the fast paths after `1/12`, in `q = r²` (`st_tail`).
-/
module

public import Mathri.Lgamma.F64.CR.FastStirC

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-! ## The tail of the series -/

private theorem rv_range (z : ℝ) : ∀ (n : ℕ) (f : ℕ → ℝ),
    rv z ((List.range n).map f) = ∑ k ∈ Finset.range n, f k * z ^ k
  | 0, f => by simp [rv]
  | n + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, rv, rv_range z n (f ∘ Nat.succ),
      Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.comp, pow_succ]; ring

/-- **The tail** `T = q·S(q)` of the series against `x²·F(x²)`, `x = 1/y`. -/
theorem st_tail (nf : Bool) {r : Binary64} (fr : Fin64 r) {x : ℝ} (x0 : 0 ≤ x)
    (x1 : x ≤ 2 / 17) (hr : |val r - x| ≤ x * (101 / 100 / 2 ^ 53)) (r0 : 0 ≤ val r) :
    let q := r * r
    let T := q * hornD nf q ((List.range 15).map fun k => fcw (11 + k))
    Fin64 T ∧ |val T - x ^ 2 * ∑ k ∈ Finset.range 15, stirA (k + 1) * (x ^ 2) ^ k| ≤
        48 / 10 ^ 21 ∧ |val T| ≤ 1 / 20000 := by
  intro q T
  have big1 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 1000 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  set X := x ^ 2 with hX
  have X0 : 0 ≤ X := by positivity
  have X1 : X ≤ 4 / 289 := by
    have := pow_le_pow_left₀ x0 x1 2
    exact this.trans (by norm_num)
  set v := val r with hv
  have va := abs_le.1 (hr.trans (mul_le_mul_of_nonneg_left
    (show (101 / 100 / 2 ^ 53 : ℝ) ≤ 1 / 2 ^ 52 by norm_num) x0))
  have vx : v ≤ x * (1 + 1 / 2 ^ 52) := by
    have e : x * (1 + 1 / 2 ^ 52) = x + x * (1 / 2 ^ 52) := by ring
    linarith only [va.2, e]
  have v1 : |v| ≤ 1 := by
    rw [abs_of_nonneg r0]
    have := mul_le_mul_of_nonneg_right x1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 52 by positivity)
    exact vx.trans (this.trans (by norm_num))
  have vv : |v * v - X| ≤ X * (20301 / 10000 / 2 ^ 53) := by
    have e : v * v - X = (v - x) * (v + x) := by rw [hX]; ring
    rw [e, abs_mul]
    have s : |v + x| ≤ x * (201 / 100) := by
      rw [abs_of_nonneg (add_nonneg r0 x0)]
      have m := mul_le_mul_of_nonneg_left (show (1 + 1 / 2 ^ 52 : ℝ) + 1 ≤ 201 / 100 by norm_num)
        x0
      have e : x * (1 + 1 / 2 ^ 52 + 1) = x * (1 + 1 / 2 ^ 52) + x := by ring
      linarith only [m, e, vx]
    refine (mul_le_mul hr s (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [hX]; ring
  have vvb : |v * v| ≤ X * (1 + 1 / 2 ^ 50) := by
    have h1 := abs_le_of_sub vv
    rw [abs_of_nonneg X0] at h1
    have m := mul_le_mul_of_nonneg_left
      (show (20301 / 10000 / 2 ^ 53 : ℝ) + 1 ≤ 1 + 1 / 2 ^ 50 by norm_num) X0
    have e : X * (20301 / 10000 / 2 ^ 53 + 1) = X * (20301 / 10000 / 2 ^ 53) + X := by ring
    linarith only [h1, m, e]
  have vv1 : |v * v| ≤ 1 := by
    have := mul_le_mul_of_nonneg_right X1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 by positivity)
    exact vvb.trans (this.trans (by norm_num))
  obtain ⟨fq, -, eq0⟩ := op_mul fr fr (vv1.trans (big1 _ (by norm_num)))
  rw [← hv] at eq0
  set qv := val (r * r) with hqv
  have eta : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
  have qX : |qv - X| ≤ X * (1 / 2 ^ 50) * (4 / 10) + 1 / 2 ^ 900 := by
    have h1 := abs_sub_le qv (v * v) X
    have h2 := mul_le_mul_of_nonneg_left vvb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have m := mul_le_mul_of_nonneg_left (show (1 / 2 ^ 53 : ℝ) * (1 + 1 / 2 ^ 50) +
      20301 / 10000 / 2 ^ 53 ≤ 1 / 2 ^ 50 * (4 / 10) by norm_num) X0
    have e : X * (1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) + 20301 / 10000 / 2 ^ 53) =
        1 / 2 ^ 53 * (X * (1 + 1 / 2 ^ 50)) + X * (20301 / 10000 / 2 ^ 53) := by ring
    have e2 : X * (1 / 2 ^ 50 * (4 / 10)) = X * (1 / 2 ^ 50) * (4 / 10) := by ring
    linarith only [h1, eq0, h2, vv, m, e, e2, eta]
  have q0 : 0 ≤ qv := by
    rw [hqv, mul_val fq]
    have := Model.roundAt_nonneg fmt (mul_nonneg r0 r0)
    exact this
  have qZ : qv ≤ 1 / 72 := by
    have h1 := (abs_le.1 qX).2
    have m := mul_le_mul_of_nonneg_right X1
      (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 * (4 / 10) by positivity)
    have e : X * (1 + 1 / 2 ^ 50 * (4 / 10)) = X + X * (1 / 2 ^ 50) * (4 / 10) := by ring
    have n : (4 / 289 : ℝ) * (1 + 1 / 2 ^ 50 * (4 / 10)) + 1 / 2 ^ 900 ≤ 1 / 72 := by norm_num
    linarith only [h1, m, e, n]
  have qa : |qv| ≤ 1 / 72 := by rwa [abs_of_nonneg q0]
  -- Horner
  obtain ⟨hwords, hco⟩ := st_words
  set ws := (List.range 15).map fun k => fc.getD (11 + k) 0 with hws
  have eqw : (List.range 15).map (fun k => fcw (11 + k)) = ws.map fw := by
    simp only [hws, List.map_map, Function.comp_def, fcw]
  have hS : stB.sum ≤ 2 ^ 60 := by norm_num [stB]
  obtain ⟨fh, eh⟩ := hornD_spec nf fq (Z := 1 / 72) qa (by norm_num) hwords hS
    (by rw [hws]; simp)
  rw [← eqw, ← hqv] at eh
  rw [← eqw] at fh
  set h := val (hornD nf (r * r) ((List.range 15).map fun k => fcw (11 + k))) with hh
  have hw : hornW (1 / 72) stB ≤ (29 / 10000 : ℝ) := by norm_num [stB, hornW, hornSum]
  have hlen : (ws.length : ℝ) = 15 := by rw [hws]; simp
  rw [hlen] at eh
  have erv : ws.map (fun w => val (fw w)) =
      (List.range 15).map fun k => val (fw (fc.getD (11 + k) 0)) := by
    simp only [hws, List.map_map, Function.comp_def]
  rw [erv, rv_range] at eh
  set F := fun z : ℝ => ∑ k ∈ Finset.range 15, stirA (k + 1) * z ^ k with hF
  have coef : |(∑ k ∈ Finset.range 15, val (fw (fc.getD (11 + k) 0)) * qv ^ k) - F qv| ≤
      ∑ k ∈ Finset.range 15, stB.getD k 0 / 2 ^ 52 * (1 / 72) ^ k := by
    rw [hF, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Finset.mem_range] at hk
    obtain ⟨c1, -⟩ := hco k hk
    rw [← sub_mul, abs_mul, abs_pow]
    exact mul_le_mul c1 (pow_le_pow_left₀ (abs_nonneg _) qa k) (by positivity)
      ((abs_nonneg _).trans c1)
  have coefv : ∑ k ∈ Finset.range 15, stB.getD k 0 / 2 ^ 52 * (1 / 72 : ℝ) ^ k ≤
      7 / 10 ^ 19 := by
    norm_num [stB, Finset.sum_range_succ]
  have X72 : X ≤ 1 / 72 := X1.trans (by norm_num)
  have Xa : |X| ≤ 1 / 72 := by rwa [abs_of_nonneg X0]
  have qX' : |qv - X| ≤ 1 / 2 ^ 55 := by
    have m := mul_le_mul_of_nonneg_right X1 (show (0 : ℝ) ≤ 1 / 2 ^ 50 * (4 / 10) by positivity)
    have e : X * (1 / 2 ^ 50) * (4 / 10) = X * (1 / 2 ^ 50 * (4 / 10)) := by ring
    have n : (4 / 289 : ℝ) * (1 / 2 ^ 50 * (4 / 10)) + 1 / 2 ^ 900 ≤ 1 / 2 ^ 55 := by norm_num
    linarith only [qX, m, e, n]
  have lip : |F qv - F X| ≤
      ∑ k ∈ Finset.range 15, stB.getD k 0 * (1 + 1 / 2 ^ 40) *
        (1 / 2 ^ 55 * k * (1 / 72) ^ (k - 1)) := by
    rw [hF, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Finset.mem_range] at hk
    obtain ⟨-, c2⟩ := hco k hk
    rw [← mul_sub, abs_mul]
    refine mul_le_mul c2 ?_ (abs_nonneg _) ((abs_nonneg _).trans c2)
    refine (abs_pow_sub_pow_le qv X k).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right qX' (Nat.cast_nonneg k))
      (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le qa Xa) _)
      (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (by positivity)
  have lipv : ∑ k ∈ Finset.range 15, stB.getD k 0 * (1 + 1 / 2 ^ 40) *
      (1 / 2 ^ 55 * k * (1 / 72 : ℝ) ^ (k - 1)) ≤ 3 / 10 ^ 20 := by
    norm_num [stB, Finset.sum_range_succ]
  have hF' : |h - F X| ≤ 205 / 10 ^ 20 := by
    have h1 := abs_sub_le h (∑ k ∈ Finset.range 15, val (fw (fc.getD (11 + k) 0)) * qv ^ k)
      (F X)
    have h2 := abs_sub_le (∑ k ∈ Finset.range 15, val (fw (fc.getD (11 + k) 0)) * qv ^ k)
      (F qv) (F X)
    have h3 := mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have n : (1 : ℝ) / 2 ^ 51 * (29 / 10000) + 15 / 2 ^ 990 + 7 / 10 ^ 19 + 3 / 10 ^ 20 ≤
        205 / 10 ^ 20 := by norm_num
    linarith only [h1, h2, eh, h3, coef, coefv, lip, lipv, n]
  have FX : |F X| ≤ 29 / 10000 := by
    have b : |F X| ≤ ∑ k ∈ Finset.range 15, stB.getD k 0 * (1 + 1 / 2 ^ 40) * (1 / 72) ^ k := by
      rw [hF]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [Finset.mem_range] at hk
      obtain ⟨-, c2⟩ := hco k hk
      rw [abs_mul, abs_pow]
      exact mul_le_mul c2 (pow_le_pow_left₀ (abs_nonneg _) Xa k) (by positivity)
        ((abs_nonneg _).trans c2)
    refine b.trans ?_
    norm_num [stB, Finset.sum_range_succ]
  have hb : |h| ≤ 3 / 1000 := by
    have h1 := abs_le_of_sub hF'
    have n : (205 : ℝ) / 10 ^ 20 + 29 / 10000 ≤ 3 / 1000 := by norm_num
    linarith only [h1, FX, n]
  have qh : |qv * h| ≤ qv * (3 / 1000) := by
    rw [abs_mul, abs_of_nonneg q0]; exact mul_le_mul_of_nonneg_left hb q0
  have qh1 : |qv * h| ≤ 1 / 24000 := by
    have := mul_le_mul_of_nonneg_right qZ (show (0 : ℝ) ≤ 3 / 1000 by positivity)
    exact qh.trans (this.trans (by norm_num))
  obtain ⟨fT, -, eT⟩ := op_mul fq fh (by
    rw [← hqv, ← hh]; exact qh1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num))))
  rw [← hqv, ← hh] at eT
  change Fin64 T at fT
  change |val T - qv * h| ≤ _ at eT
  refine ⟨fT, ?_, ?_⟩
  · have e : val T - X * F X = (val T - qv * h) + qv * (h - F X) + (qv - X) * F X := by ring
    change |val T - X * F X| ≤ _
    have qX2 : qv ≤ X * (1 + 1 / 2 ^ 49) + 1 / 2 ^ 900 := by
      have h1 := (abs_le.1 qX).2
      have m := mul_le_mul_of_nonneg_left
        (show (1 / 2 ^ 50 : ℝ) * (8 / 10) + 1 ≤ 1 + 1 / 2 ^ 49 by norm_num) X0
      have e : X * (1 / 2 ^ 50 * (4 / 10) + 1) = X * (1 / 2 ^ 50) * (4 / 10) + X := by ring
      linarith only [h1, m, e]
    have h1 : |val T - qv * h| ≤ qv * (34 / 10 ^ 20) + 1 / 2 ^ 1000 := by
      refine eT.trans (add_le_add ?_ le_rfl)
      refine (mul_le_mul_of_nonneg_left qh (by positivity)).trans ?_
      have m := mul_le_mul_of_nonneg_left
        (show (1 / 2 ^ 53 : ℝ) * (3 / 1000) ≤ 34 / 10 ^ 20 by norm_num) q0
      have e : 1 / 2 ^ 53 * (qv * (3 / 1000)) = qv * (1 / 2 ^ 53 * (3 / 1000)) := by ring
      linarith only [m, e]
    have h2 : |qv * (h - F X)| ≤ qv * (205 / 10 ^ 20) := by
      rw [abs_mul, abs_of_nonneg q0]; exact mul_le_mul_of_nonneg_left hF' q0
    have h3 : |(qv - X) * F X| ≤
        (X * (1 / 2 ^ 50) * (4 / 10) + 1 / 2 ^ 900) * (29 / 10000) := by
      rw [abs_mul]; exact mul_le_mul qX FX (abs_nonneg _) (by positivity)
    have h4 : |val T - X * F X| ≤ qv * (239 / 10 ^ 20) +
        X * (1 / 2 ^ 50 * (4 / 10) * (29 / 10000)) + 1 / 2 ^ 800 := by
      rw [e]
      refine ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans ?_
      have n : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 900 * (29 / 10000) ≤ 1 / 2 ^ 800 := by norm_num
      have e' : qv * (34 / 10 ^ 20) + 1 / 2 ^ 1000 + qv * (205 / 10 ^ 20) +
          (X * (1 / 2 ^ 50) * (4 / 10) + 1 / 2 ^ 900) * (29 / 10000) =
          qv * (239 / 10 ^ 20) + X * (1 / 2 ^ 50 * (4 / 10) * (29 / 10000)) +
          (1 / 2 ^ 1000 + 1 / 2 ^ 900 * (29 / 10000)) := by ring
      rw [e']; exact add_le_add le_rfl n
    have m1 := mul_le_mul_of_nonneg_right qX2 (show (0 : ℝ) ≤ 239 / 10 ^ 20 by positivity)
    have m2 := mul_le_mul_of_nonneg_right X1 (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 49) * (239 / 10 ^ 20) +
      1 / 2 ^ 50 * (4 / 10) * (29 / 10000) by positivity)
    have n : (4 / 289 : ℝ) * ((1 + 1 / 2 ^ 49) * (239 / 10 ^ 20) +
        1 / 2 ^ 50 * (4 / 10) * (29 / 10000)) + 1 / 2 ^ 900 * (239 / 10 ^ 20) + 1 / 2 ^ 800 ≤
        48 / 10 ^ 21 := by norm_num
    have e2 : (X * (1 + 1 / 2 ^ 49) + 1 / 2 ^ 900) * (239 / 10 ^ 20) +
        X * (1 / 2 ^ 50 * (4 / 10) * (29 / 10000)) =
        X * ((1 + 1 / 2 ^ 49) * (239 / 10 ^ 20) + 1 / 2 ^ 50 * (4 / 10) * (29 / 10000)) +
        1 / 2 ^ 900 * (239 / 10 ^ 20) := by ring
    linarith only [h4, m1, m2, n, e2]
  · have h1 := abs_le_of_sub eT
    have m := mul_le_mul_of_nonneg_left qh1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 24000) + 1 / 2 ^ 1000 + 1 / 24000 ≤ 1 / 20000 := by
      norm_num
    linarith only [h1, m, qh1, n]

end Mathri.Lgamma
