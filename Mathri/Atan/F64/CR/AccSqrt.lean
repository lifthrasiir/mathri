/-
The square root of the binary64 `asin`/`acos` accurate path: `arcSqrt D A` within `2^-145` of
`√(F² - A²)`, relatively.

`W = F² - A² ≥ 2^327` (from `A ≤ F - 2^137`) is scaled by `4^k` into `V ∈ [2^378, 2^380)`,
`wt = ⌊V/F⌋ ∈ [2^188, 2^190)` indexes the seed (`z = wt/F = r²`, `r = √z`), four Newton steps
(`AccSqrtNewton`) bring `y·r/F` within `(13/16)·2^-145` of `1`, and `S = ⌊⌊wt·y/F⌋/2^k⌋` is then
within `√W·(13/16)·2^-145 + 4` of `√W = √V/2^k`.
-/
module

public import Mathri.Atan.F64.CR.AccInst
public import Mathri.Atan.F64.CR.AccSqrtNewton

@[expose] public section

namespace Mathri.Atan

/-! ## Normalization, on natural numbers -/

set_option exponentiation.threshold 400 in
private theorem arcSq_W {A : ℕ} (h0 : 0 < A) (h1 : A + 2 ^ 137 ≤ aF) :
    2 ^ 327 ≤ aF * aF - A * A ∧ aF * aF - A * A < 2 ^ 380 := by
  unfold aF at h1 ⊢
  have hA : A ≤ 2 ^ 190 - 2 ^ 137 := by omega
  have hAA : A * A ≤ (2 ^ 190 - 2 ^ 137) * (2 ^ 190 - 2 ^ 137) := Nat.mul_le_mul hA hA
  have hp : 0 < A * A := Nat.mul_pos h0 h0
  norm_num at hAA ⊢
  omega

set_option exponentiation.threshold 400 in
theorem arcSq_V {W : ℕ} (hW0 : 2 ^ 327 ≤ W) (hW1 : W < 2 ^ 380) :
    2 ^ 378 ≤ W * 4 ^ arcSqK W ∧ W * 4 ^ arcSqK W < 2 ^ 380 ∧ arcSqK W ≤ 26 := by
  have hne : W ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos 327) hW0)
  have hL1 := Nat.log2_self_le hne
  have hL2 := Nat.lt_log2_self (n := W)
  have hL3 : 327 ≤ W.log2 := (Nat.le_log2 hne).2 hW0
  have hL4 : W.log2 < 380 := (Nat.log2_lt hne).2 hW1
  unfold arcSqK
  generalize W.log2 = L at hL1 hL2 hL3 hL4
  have hk : 378 ≤ L + 2 * ((379 - L) / 2) ∧ L + 1 + 2 * ((379 - L) / 2) ≤ 380 ∧
      (379 - L) / 2 ≤ 26 := by omega
  generalize (379 - L) / 2 = k at hk ⊢
  have e4 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [e4]
  refine ⟨?_, ?_, hk.2.2⟩
  · calc 2 ^ 378 ≤ 2 ^ (L + 2 * k) := Nat.pow_le_pow_right (by norm_num) hk.1
      _ = 2 ^ L * 2 ^ (2 * k) := pow_add _ _ _
      _ ≤ W * 2 ^ (2 * k) := Nat.mul_le_mul_right _ hL1
  · calc W * 2 ^ (2 * k) < 2 ^ (L + 1) * 2 ^ (2 * k) :=
          Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
      _ = 2 ^ (L + 1 + 2 * k) := (pow_add _ _ _).symm
      _ ≤ 2 ^ 380 := Nat.pow_le_pow_right (by norm_num) hk.2.1

set_option exponentiation.threshold 400 in
theorem arcSq_wt {V : ℕ} (h0 : 2 ^ 378 ≤ V) (h1 : V < 2 ^ 380) :
    2 ^ 188 ≤ V / aF ∧ V / aF < 2 ^ 190 := by
  unfold aF
  constructor
  · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add]; exact h0
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]; exact h1

set_option exponentiation.threshold 400 in
theorem arcSq_idx {wt : ℕ} (h0 : 2 ^ 188 ≤ wt) (h1 : wt < 2 ^ 190) :
    256 ≤ wt / 2 ^ 180 % 1024 ∧ wt / 2 ^ 180 % 1024 < 1024 ∧
      wt / 2 ^ 180 % 1024 * 2 ^ 180 ≤ wt ∧ wt < (wt / 2 ^ 180 % 1024 + 1) * 2 ^ 180 := by
  have h : wt / 2 ^ 180 < 1024 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact lt_of_lt_of_eq h1 (by norm_num)
  rw [Nat.mod_eq_of_lt h]
  refine ⟨?_, h, Nat.div_mul_le_self _ _, ?_⟩
  · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    exact le_of_eq_of_le (by norm_num) h0
  · rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (Nat.two_pow_pos _)

/-! ## The seed and the final scaling, on reals -/

/-- The seed `SD[i]·2^178` is within `1/950` of `F/√z` for `z = r² ∈ [i/1024, (i+1)/1024]`. -/
theorem arcSq_seed {s i : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hsd : (1 - 1 / 950 : ℝ) ^ 2 * 2 ^ 24 ≤ (s : ℝ) ^ 2 * (i / 1024) ∧
      (s : ℝ) ^ 2 * ((i + 1) / 1024) ≤ (1 + 1 / 950 : ℝ) ^ 2 * 2 ^ 24)
    (hz1 : (i : ℝ) / 1024 ≤ r ^ 2) (hz2 : r ^ 2 ≤ ((i : ℝ) + 1) / 1024) :
    |((s * 2 ^ 178 : ℕ) : ℝ) * r / 2 ^ 190 - 1| ≤ 1 / 950 := by
  have e : ((s * 2 ^ 178 : ℕ) : ℝ) * r / 2 ^ 190 = s * r / 2 ^ 12 := by push_cast; ring
  rw [e]
  generalize hu : (s : ℝ) * r / 2 ^ 12 = u
  have hu0 : 0 ≤ u := by rw [← hu]; positivity
  have hu2 : u ^ 2 * 2 ^ 24 = (s : ℝ) ^ 2 * r ^ 2 := by rw [← hu]; ring
  have hs2 : 0 ≤ (s : ℝ) ^ 2 := sq_nonneg _
  have a1 := mul_le_mul_of_nonneg_left hz1 hs2
  have a2 := mul_le_mul_of_nonneg_left hz2 hs2
  have b1 : (1 - 1 / 950 : ℝ) ^ 2 ≤ u ^ 2 := by linarith only [hsd.1, a1, hu2]
  have b2 : u ^ 2 ≤ (1 + 1 / 950 : ℝ) ^ 2 := by linarith only [hsd.2, a2, hu2]
  have c1 : 1 - 1 / 950 ≤ u := (sq_le_sq₀ (by norm_num) hu0).1 b1
  have c2 : u ≤ 1 + 1 / 950 := (sq_le_sq₀ hu0 (by norm_num)).1 b2
  rw [abs_le]; constructor <;> linarith only [c1, c2]

/-- `√V - T ≤ 1` for `T² ≤ V < T² + F`, `T ≥ F/2`. -/
theorem arcSq_sqrtV {V T F : ℝ} (hF : 0 < F) (hT : F / 2 ≤ T) (h1 : T ^ 2 ≤ V) (h2 : V < T ^ 2 + F) :
    T ≤ √V ∧ √V ≤ T + 1 := by
  have hT0 : 0 ≤ T := by linarith only [hT, hF]
  have hV0 : 0 ≤ V := le_trans (sq_nonneg T) h1
  have hs := Real.sq_sqrt hV0
  have hs0 := Real.sqrt_nonneg V
  have c1 : T ≤ √V := (sq_le_sq₀ hT0 hs0).1 (by rw [hs]; exact h1)
  refine ⟨c1, ?_⟩
  have d : (√V - T) * (√V + T) < F := by
    have : (√V - T) * (√V + T) = √V ^ 2 - T ^ 2 := by ring
    rw [this, hs]; linarith only [h2]
  have d2 : (√V - T) * F ≤ (√V - T) * (√V + T) :=
    mul_le_mul_of_nonneg_left (by linarith only [hT, c1]) (by linarith only [c1])
  have d3 : (√V - T) * F < 1 * F := by linarith only [d, d2]
  linarith only [lt_of_mul_lt_mul_right d3 hF.le]

/-- The final scaling: `S·K ≈ S' ≈ T·u` with `T ≈ √W·K`, `|u - 1| ≤ b`. -/
private theorem arcSq_final_gen {sW K T u S' S b c : ℝ} (hK : 1 ≤ K) (hsW0 : 0 ≤ sW) (hb : b ≤ 1)
    (hc : 4 + sW * b ≤ sW * c) (hT1 : T ≤ sW * K) (hT2 : sW * K ≤ T + 1) (hu : |u - 1| ≤ b)
    (hS'1 : S' ≤ T * u) (hS'2 : T * u < S' + 1) (hS1 : S * K ≤ S') (hS2 : S' < (S + 1) * K) :
    |S - sW| ≤ sW * c := by
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  have hK0 : 0 < K := by linarith only [hK]
  have hb0 : 0 ≤ b := le_trans (abs_nonneg _) hu
  have hu0 : 0 ≤ u := by linarith only [hu1, hb]
  have hsK : 0 ≤ sW * K := mul_nonneg hsW0 hK0.le
  have up1 : T * u ≤ sW * K * u := mul_le_mul_of_nonneg_right hT1 hu0
  have up2 : sW * K * u ≤ sW * K * (1 + b) := mul_le_mul_of_nonneg_left (by linarith only [hu2]) hsK
  have up3 : S * K ≤ (sW * (1 + b)) * K := by linarith only [hS1, hS'1, up1, up2]
  have up : S ≤ sW * (1 + b) := le_of_mul_le_mul_right up3 hK0
  have lo1 : (sW * K - 1) * u ≤ T * u := mul_le_mul_of_nonneg_right (by linarith only [hT2]) hu0
  have lo2 : sW * K * (1 - b) ≤ sW * K * u := mul_le_mul_of_nonneg_left (by linarith only [hu1]) hsK
  have lo3 : (sW * (1 - b) - 4) * K < S * K := by
    have : (sW * K - 1) * u = sW * K * u - u := by ring
    linarith only [hS2, hS'2, lo1, lo2, this, hu2, hK, hb]
  have lo : sW * (1 - b) - 4 < S := lt_of_mul_lt_mul_right lo3 hK0.le
  rw [abs_le]; constructor <;> linarith only [up, lo, hc, hb0, hsW0]

-- Unifying the powers `2 ^ 190 : ℝ` of different elaborations exceeds the default depth.
set_option maxRecDepth 4000 in
theorem arcSq_final {sW K T u S' S : ℝ} (hK : 1 ≤ K) (hsW : 2 ^ 160 ≤ sW)
    (hT1 : T ≤ sW * K) (hT2 : sW * K ≤ T + 1) (hu : |u - 1| ≤ 13 / 16 / 2 ^ 145)
    (hS'1 : S' ≤ T * u) (hS'2 : T * u < S' + 1) (hS1 : S * K ≤ S') (hS2 : S' < (S + 1) * K) :
    |S - sW| ≤ sW / 2 ^ 145 := by
  have hsW0 : 0 ≤ sW := le_trans (by positivity) hsW
  have h4 : 4 + sW * (13 / 16 / 2 ^ 145) ≤ sW * (1 / 2 ^ 145) := by
    have := mul_le_mul_of_nonneg_right hsW (by positivity : (0 : ℝ) ≤ 3 / 16 / 2 ^ 145)
    have e : (2 : ℝ) ^ 160 * (3 / 16 / 2 ^ 145) = 6144 := by norm_num
    rw [e] at this
    have e2 : sW * (1 / 2 ^ 145) = sW * (13 / 16 / 2 ^ 145) + sW * (3 / 16 / 2 ^ 145) := by ring
    rw [e2]; linarith only [this]
  rw [div_eq_mul_one_div]
  exact arcSq_final_gen hK hsW0 (by norm_num) h4 hT1 hT2 hu hS'1 hS'2 hS1 hS2

/-! ## The theorem -/

set_option exponentiation.threshold 400 in
/-- The scaled square root: `√V = √W·2^k` for `V = W·4^k`, and `√W ≥ 2^160`. -/
theorem arcSq_sqrtW {W V k : ℕ} (hV : W * 4 ^ k = V) (hW : 2 ^ 327 ≤ W) :
    √(V : ℝ) = √(W : ℝ) * 2 ^ k ∧ 2 ^ 160 ≤ √(W : ℝ) := by
  constructor
  · rw [← hV]
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg _), show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  · rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
    have : ((2 ^ 327 : ℕ) : ℝ) ≤ W := by exact_mod_cast hW
    exact le_trans (by norm_num) this

-- Unifying the powers `2 ^ 190 : ℝ` of different elaborations exceeds the default depth.
set_option maxRecDepth 4000 in
theorem arcSqrt_spec {D : ArcAccData} (hD : ArcAccInst D) {A : ℕ} (h0 : 0 < A) (h1 : A + 2 ^ 137 ≤ aF) :
    |(arcSqrt D A : ℝ) - √((aF : ℝ) ^ 2 - (A : ℝ) ^ 2)| ≤ √((aF : ℝ) ^ 2 - (A : ℝ) ^ 2) / 2 ^ 145 := by
  obtain ⟨hW0, hW1⟩ := arcSq_W h0 h1
  have hA : A ≤ aF := (Nat.le_add_right A _).trans h1
  have hAA : A * A ≤ aF * aF := Nat.mul_le_mul hA hA
  have hWr : (aF : ℝ) ^ 2 - (A : ℝ) ^ 2 = ((aF * aF - A * A : ℕ) : ℝ) := by
    rw [Nat.cast_sub hAA]; push_cast; ring
  rw [hWr]
  unfold arcSqrt
  dsimp only
  generalize aF * aF - A * A = W at hW0 hW1 ⊢
  obtain ⟨hV0, hV1, -⟩ := arcSq_V hW0 hW1
  generalize arcSqK W = k at hV0 hV1 ⊢
  generalize hV : W * 4 ^ k = V at hV0 hV1 ⊢
  obtain ⟨hsV, hsW⟩ := arcSq_sqrtW hV hW0
  obtain ⟨hwt0, hwt1⟩ := arcSq_wt hV0 hV1
  have hVa : V / 2 ^ 190 * 2 ^ 190 ≤ V := Nat.div_mul_le_self _ _
  have hVb : V < (V / 2 ^ 190 + 1) * 2 ^ 190 := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (Nat.two_pow_pos _)
  generalize V / aF = wt at hwt0 hwt1 hVa hVb ⊢
  obtain ⟨hi0, hi1, hi2, hi3⟩ := arcSq_idx hwt0 hwt1
  generalize wt / 2 ^ 180 % 1024 = i at hi0 hi1 hi2 hi3 ⊢
  -- `r = √(wt/F)`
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
  -- the seed and the Newton steps
  have hiR2 : (i : ℝ) * 2 ^ 180 ≤ wt := by exact_mod_cast hi2
  have hiR3 : (wt : ℝ) < (i + 1) * 2 ^ 180 := by exact_mod_cast hi3
  have hz1 : (i : ℝ) / 1024 ≤ r ^ 2 := by
    rw [hr2, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hiR2]
  have hz2 : r ^ 2 ≤ ((i : ℝ) + 1) / 1024 := by
    rw [hr2, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hiR3]
  have hy := arcRsqStep_iter hr0 hr1 hr (arcSq_seed hr0 (hD.sd i hi0 hi1) hz1 hz2)
  generalize (arcRsqStep wt)^[4] (D.SD.getD i 0 * 2 ^ 178) = y at hy ⊢
  -- `S' = ⌊wt·y/F⌋`, `S = ⌊S'/2^k⌋`
  have hS'a : (wt * y / 2 ^ 190 : ℕ) * 2 ^ 190 ≤ wt * y := Nat.div_mul_le_self _ _
  have hS'b : wt * y < (wt * y / 2 ^ 190 + 1) * 2 ^ 190 := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (Nat.two_pow_pos _)
  generalize wt * y / aF = S' at hS'a hS'b ⊢
  have hSa : S' / 2 ^ k * 2 ^ k ≤ S' := Nat.div_mul_le_self _ _
  have hSb : S' < (S' / 2 ^ k + 1) * 2 ^ k := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (Nat.two_pow_pos _)
  generalize S' / 2 ^ k = S at hSa hSb ⊢
  -- to reals
  have hS'aR : (S' : ℝ) * 2 ^ 190 ≤ wt * y := by exact_mod_cast hS'a
  have hS'bR : (wt : ℝ) * y < (S' + 1) * 2 ^ 190 := by exact_mod_cast hS'b
  have hSaR : (S : ℝ) * 2 ^ k ≤ S' := by exact_mod_cast hSa
  have hSbR : (S' : ℝ) < (S + 1) * 2 ^ k := by exact_mod_cast hSb
  have hVaR : (wt : ℝ) * 2 ^ 190 ≤ V := by exact_mod_cast hVa
  have hVbR : (V : ℝ) < (wt + 1) * 2 ^ 190 := by exact_mod_cast hVb
  -- `T = r·F`, `T² = wt·F`, `T·u = wt·y/F`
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

end Mathri.Atan
