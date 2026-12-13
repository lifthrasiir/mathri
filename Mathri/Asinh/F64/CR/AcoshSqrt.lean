/-
The square root of the accurate path of the binary64 `acosh_cr`: `asinh`'s (`Mathri.Asinh.asSqrt`,
atan's) on any `2^320 ≤ W < 2^380`, within `2^-145·√W`. `acosh` needs it down to `W ≈ 2^325`
(`A² - 2^376` at `x = 1 + 2^-52`), below the `2^327` of `Mathri.Asinh.asSqrt_spec`.
-/
module

public import Mathri.Asinh.F64.CR.Acc
public import Mathri.Atan.F64.CR.AccSqrt
import Mathri.Atan.F64.CR.LinSqrt
import Mathri.Atan.F64.CR.AccSqrtNewton

@[expose] public section

namespace Mathri.Asinh

open Mathri.Atan

set_option exponentiation.threshold 400 in
/-- The scaled square root: `√V = √W·2^k` for `V = W·4^k`, and `√W ≥ 2^160`. -/
private theorem acCRSq_sqrtW {W V k : ℕ} (hV : W * 4 ^ k = V) (hW : 2 ^ 320 ≤ W) :
    √(V : ℝ) = √(W : ℝ) * 2 ^ k ∧ 2 ^ 160 ≤ √(W : ℝ) := by
  constructor
  · rw [← hV]
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _), show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  · rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    have : ((2 ^ 320 : ℕ) : ℝ) ≤ W := by exact_mod_cast hW
    exact le_trans (by norm_num) this

-- Unifying the powers `2 ^ 190 : ℝ` of different elaborations exceeds the default depth.
set_option maxRecDepth 4000 in
/-- **The square root**: `S` within `2^-145·√W` of `√W`, for `2^320 ≤ W < 2^380`. -/
theorem acCRSqrt_spec {D : ArcAccData} (hD : ArcAccInst D) {W : ℕ} (hW0 : 2 ^ 320 ≤ W)
    (hW1 : W < 2 ^ 380) : |(asSqrt D W : ℝ) - √(W : ℝ)| ≤ √(W : ℝ) / 2 ^ 145 := by
  unfold asSqrt
  dsimp only
  obtain ⟨-, hV0, hV1⟩ := sqk_facts hW0 hW1
  generalize arcSqK W = k at hV0 hV1 ⊢
  generalize hV : W * 4 ^ k = V at hV0 hV1 ⊢
  obtain ⟨hsV, hsW⟩ := acCRSq_sqrtW hV hW0
  obtain ⟨hwt0, hwt1⟩ := arcSq_wt hV0 hV1
  have hVa : V / 2 ^ 190 * 2 ^ 190 ≤ V := Nat.div_mul_le_self _ _
  have hVb : V < (V / 2 ^ 190 + 1) * 2 ^ 190 := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (Nat.two_pow_pos _)
  generalize V / aF = wt at hwt0 hwt1 hVa hVb ⊢
  obtain ⟨hi0, hi1, hi2, hi3⟩ := arcSq_idx hwt0 hwt1
  generalize wt / 2 ^ 180 % 1024 = i at hi0 hi1 hi2 hi3 ⊢
  have hwtR0 : (2 : ℝ) ^ 188 ≤ wt := by exact_mod_cast hwt0
  have hwtR1 : (wt : ℝ) < 2 ^ 190 := by exact_mod_cast hwt1
  have hz0 : (0 : ℝ) ≤ wt / 2 ^ 190 := by positivity
  generalize hr_def : √((wt : ℝ) / 2 ^ 190) = r
  have hr0 : 0 ≤ r := by rw [← hr_def]; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = wt / 2 ^ 190 := by rw [← hr_def]; exact Real.sq_sqrt hz0
  have hr : r ^ 2 * 2 ^ 190 = wt := by rw [hr2]; field_simp
  have hr1 : r ≤ 1 := by
    refine (sq_le_sq₀ hr0 zero_le_one).1 ?_
    rw [hr2, one_pow, div_le_one (by positivity)]; exact hwtR1.le
  have hrh : 1 / 2 ≤ r := by
    refine (sq_le_sq₀ (by norm_num) hr0).1 ?_
    rw [hr2, le_div_iff₀ (by positivity)]; linarith only [hwtR0]
  have hiR2 : (i : ℝ) * 2 ^ 180 ≤ wt := by exact_mod_cast hi2
  have hiR3 : (wt : ℝ) < (i + 1) * 2 ^ 180 := by exact_mod_cast hi3
  have hz1 : (i : ℝ) / 1024 ≤ r ^ 2 := by
    rw [hr2, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hiR2]
  have hz2 : r ^ 2 ≤ ((i : ℝ) + 1) / 1024 := by
    rw [hr2, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hiR3]
  have hy := arcRsqStep_iter hr0 hr1 hr (arcSq_seed hr0 (hD.sd i hi0 hi1) hz1 hz2)
  generalize (arcRsqStep wt)^[4] (D.SD.getD i 0 * 2 ^ 178) = y at hy ⊢
  have hS'a : (wt * y / 2 ^ 190 : ℕ) * 2 ^ 190 ≤ wt * y := Nat.div_mul_le_self _ _
  have hS'b : wt * y < (wt * y / 2 ^ 190 + 1) * 2 ^ 190 := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (Nat.two_pow_pos _)
  generalize wt * y / aF = S' at hS'a hS'b ⊢
  have hSa : S' / 2 ^ k * 2 ^ k ≤ S' := Nat.div_mul_le_self _ _
  have hSb : S' < (S' / 2 ^ k + 1) * 2 ^ k := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (Nat.two_pow_pos _)
  generalize S' / 2 ^ k = S at hSa hSb ⊢
  have hS'aR : (S' : ℝ) * 2 ^ 190 ≤ wt * y := by exact_mod_cast hS'a
  have hS'bR : (wt : ℝ) * y < (S' + 1) * 2 ^ 190 := by exact_mod_cast hS'b
  have hSaR : (S : ℝ) * 2 ^ k ≤ S' := by exact_mod_cast hSa
  have hSbR : (S' : ℝ) < (S + 1) * 2 ^ k := by exact_mod_cast hSb
  have hVaR : (wt : ℝ) * 2 ^ 190 ≤ V := by exact_mod_cast hVa
  have hVbR : (V : ℝ) < (wt + 1) * 2 ^ 190 := by exact_mod_cast hVb
  have hT2 : (r * 2 ^ 190) ^ 2 = wt * 2 ^ 190 := by rw [mul_pow, ← hr]; ring
  have hTu : r * 2 ^ 190 * ((y : ℝ) * r / 2 ^ 190) * 2 ^ 190 = wt * y := by
    rw [← hr]; field_simp
  obtain ⟨hTV1, hTV2⟩ := arcSq_sqrtV (F := 2 ^ 190) (T := r * 2 ^ 190) (V := V) (by positivity)
    (by linarith only [hrh]) (by rw [hT2]; exact hVaR) (by rw [hT2]; linarith only [hVbR])
  rw [hsV] at hTV1 hTV2
  refine arcSq_final (K := 2 ^ k) (T := r * 2 ^ 190) (u := (y : ℝ) * r / 2 ^ 190) (S' := S')
    (one_le_pow₀ (by norm_num)) hsW hTV1 hTV2 hy ?_ ?_ hSaR hSbR
  · refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 190)
    rw [hTu]; exact hS'aR
  · refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℝ) ≤ 2 ^ 190)
    rw [hTu]; exact hS'bR

end Mathri.Asinh
