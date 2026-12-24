/-
`tgTiny_spec`: below `2^-106` in magnitude, `tgTiny` is the cell of `|Γ(x)|`, without the axiom.

With `a = |x|`: `1/a - 2/3 ≤ Γ(a) < 1/a` and `1/a < |Γ(-a)| ≤ 1/(a(1 - a))`. For `a = 2^-B`,
`Γ` is just below `2^B` for `x > 0` and just above for `x < 0`. Otherwise `1/a = 2^-e/M` is at
least `2^(B - 53)/M > a/(1 - a)·(1/a)` from every point of the grid.
-/
module

public import Mathri.Tgamma.F64.CR.Acc
public import Mathri.Lgamma.F64.CR.AccOut
import Mathri.Real.GammaBounds
import Mathlib.NumberTheory.Harmonic.GammaDeriv

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Lgamma

set_option exponentiation.threshold 2500
set_option maxRecDepth 20000

/-- `Γ(a)` is just below `1/a`. -/
private theorem gamma_tiny_pos {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 4) :
    1 / a - 2 / 3 ≤ Real.Gamma a ∧ Real.Gamma a < 1 / a := by
  have hrec : Real.Gamma (1 + a) = a * Real.Gamma a := by
    rw [add_comm, Real.Gamma_add_one h0.ne']
  have hlt := (Mathri.Real.gamma_one_add_pos h0 h1).2
  have hc := Real.convexOn_Gamma
  have s := hc.le_slope_of_hasDerivAt (x := 1) (y := 1 + a) (f' := -Real.eulerMascheroniConstant)
    (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by linarith only [h0]))
    (by linarith only [h0]) Real.hasDerivAt_Gamma_one
  rw [slope_def_field, Real.Gamma_one, show (1 : ℝ) + a - 1 = a by ring, le_div_iff₀ h0] at s
  have hg := Real.eulerMascheroniConstant_lt_two_thirds
  have hga := mul_le_mul_of_nonneg_right hg.le h0.le
  have e : Real.Gamma a = Real.Gamma (1 + a) / a := by
    rw [hrec]; field_simp
  rw [e]
  constructor
  · rw [le_div_iff₀ h0, sub_mul, one_div, inv_mul_cancel₀ h0.ne']
    linarith only [s, hga]
  · exact div_lt_div_of_pos_right hlt h0

/-- `|Γ(-a)|` is just above `1/a`. -/
private theorem gamma_tiny_neg {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 4) :
    1 / a < |Real.Gamma (-a)| ∧ |Real.Gamma (-a)| ≤ 1 / (a * (1 - a)) := by
  have h1a : (0 : ℝ) < 1 - a := by linarith only [h1]
  have hrec : Real.Gamma (1 + -a) = -a * Real.Gamma (-a) := by
    rw [add_comm, Real.Gamma_add_one (by linarith only [h0])]
  have hlt := (Mathri.Real.gamma_one_add_neg (h := -a) (by linarith only [h0])
    (by linarith only [h1])).1
  have h2 : Real.Gamma (2 + -a) ≤ 1 :=
    Mathri.Real.gamma_le_one (by linarith only [h1]) (by linarith only [h0])
  have hrec2 : Real.Gamma (2 + -a) = (1 - a) * Real.Gamma (1 + -a) := by
    rw [show (2 : ℝ) + -a = (1 + -a) + 1 by ring, Real.Gamma_add_one (by linarith only [h1a])]
    ring
  have hg1 : 0 < Real.Gamma (1 + -a) := lt_trans one_pos hlt
  have e : |Real.Gamma (-a)| = Real.Gamma (1 + -a) / a := by
    have e1 : Real.Gamma (-a) = -(Real.Gamma (1 + -a) / a) := by
      rw [hrec]; field_simp
    rw [e1, abs_neg, abs_of_pos (div_pos hg1 h0)]
  rw [e]
  refine ⟨div_lt_div_of_pos_right hlt h0, ?_⟩
  rw [div_le_div_iff₀ h0 (mul_pos h0 h1a), one_mul]
  have h3 : (1 - a) * Real.Gamma (1 + -a) ≤ 1 := hrec2 ▸ h2
  have h4 := mul_le_mul_of_nonneg_left h3 h0.le
  linarith only [h4]

/-- A value strictly inside the cell `n` (below the overflow threshold) or past it. -/
private def TgCellOK (G : ℝ) (n : ℕ) : Prop :=
  (G < 2 ^ 1024 → F64.g54 n < G ∧ G < F64.g54 (n + 1)) ∧ (2 ^ 1024 ≤ G ↔ n = 2047 * 2 ^ 53)

private theorem ok_over {G : ℝ} (h : 2 ^ 1024 ≤ G) : TgCellOK G (2047 * 2 ^ 53) :=
  ⟨fun hc => absurd hc (not_lt.2 h), fun _ => rfl, fun _ => h⟩

private theorem ok_cell {G : ℝ} {n : ℕ} (hn : n < 2047 * 2 ^ 53) (h1 : F64.g54 n < G)
    (h2 : G < F64.g54 (n + 1)) (h3 : G < 2 ^ 1024) : TgCellOK G n :=
  ⟨fun _ => ⟨h1, h2⟩, fun h => absurd h3 (not_lt.2 h), fun h => absurd h (by omega)⟩

/-- Powers of two: `Γ(2^-B)` just below `2^B`, `|Γ(-2^-B)|` just above. -/
private theorem tiny_pow2 {neg : Bool} {G : ℝ} {B : ℤ} (hB : 107 ≤ B)
    (hpos : neg = false → (2 : ℝ) ^ B - 2 / 3 ≤ G ∧ G < 2 ^ B)
    (hneg : neg = true → (2 : ℝ) ^ B < G ∧ G ≤ 2 ^ B + 2) :
    TgCellOK G (if 1024 < B then 2047 * 2 ^ 53
      else ((B + 1022) * 2 ^ 53 + 2 ^ 53).toNat - (if neg then 0 else 1)) := by
  have h2B : (2 : ℝ) ^ (107 : ℤ) ≤ 2 ^ B := zpow_le_zpow_right₀ (by norm_num) hB
  have n107 : (2 : ℝ) ^ (107 : ℤ) = 2 ^ 107 := by norm_num
  have h54 : ((2 : ℝ) ^ (54 : ℤ)) = 2 ^ 54 := by norm_num
  by_cases hov : 1024 < B
  · rw [ite_eq_left hov]
    refine ok_over ?_
    have h1 : (2 : ℝ) ^ (1025 : ℤ) ≤ 2 ^ B := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have n1 : (2 : ℝ) ^ 1024 + 1 ≤ 2 ^ (1025 : ℤ) := by norm_num
    cases neg
    · have := (hpos rfl).1
      linarith only [this, h1, n1]
    · have h2 := (hneg rfl).1
      linarith only [h2, h1, n1]
  rw [ite_eq_right hov]
  have hnat : ((B + 1022) * 2 ^ 53 + 2 ^ 53).toNat = (B + 1022).toNat * 2 ^ 53 + 2 ^ 53 := by
    omega
  have htop : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_num
  cases neg
  swap
  · obtain ⟨h1, h2⟩ := hneg rfl
    simp only [↓reduceIte, Nat.sub_zero]
    rw [hnat]
    rcases lt_or_eq_of_le (not_lt.1 hov) with hlt | heq
    swap
    · rw [show (B + 1022).toNat * 2 ^ 53 + 2 ^ 53 = 2047 * 2 ^ 53 by omega]
      refine ok_over ?_
      rw [heq, htop] at h1
      exact h1.le
    have g0 := g54_binade (B := B) (b := 2 ^ 53) (by omega) le_rfl (by norm_num)
    have g1 := g54_binade (B := B) (b := 2 ^ 53 + 1) (by omega) (by omega) (by omega)
    rw [← add_assoc] at g1
    have e0 : ((2 ^ 53 : ℕ) : ℝ) * 2 ^ (B - 53) = 2 ^ B := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show ((53 : ℕ) : ℤ) + (B - 53) = B by push_cast; ring]
    have e1 : ((2 ^ 53 + 1 : ℕ) : ℝ) * 2 ^ (B - 53) = 2 ^ B + 2 ^ (B - 53) := by
      rw [Nat.cast_add, add_mul, e0, Nat.cast_one, one_mul]
    have hu : (2 : ℝ) ^ (54 : ℤ) ≤ 2 ^ (B - 53) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have n3 : (2 : ℝ) < 2 ^ 54 := by norm_num
    have hG : G < 2 ^ B + 2 ^ (B - 53) := by linarith only [h2, hu, h54, n3]
    refine ok_cell (by omega) (by rw [g0, e0]; exact h1) (by rw [g1, e1]; exact hG) ?_
    have h3 : (2 : ℝ) ^ B ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have n4 : (2 : ℝ) ^ (1023 : ℤ) + 2 < 2 ^ 1024 := by norm_num
    linarith only [h2, h3, n4]
  · obtain ⟨h1, h2⟩ := hpos rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hnat, show (B + 1022).toNat * 2 ^ 53 + 2 ^ 53 - 1 =
      (B - 1 + 1022).toNat * 2 ^ 53 + (2 ^ 54 - 1) by omega]
    have g0 := g54_binade (B := B - 1) (b := 2 ^ 54 - 1) (by omega) (by omega) (by omega)
    have g1 := g54_binade (B := B - 1) (b := 2 ^ 54) (by omega) (by omega) le_rfl
    have e : (B - 1 + 1022).toNat * 2 ^ 53 + (2 ^ 54 - 1) + 1 =
        (B - 1 + 1022).toNat * 2 ^ 53 + 2 ^ 54 := by omega
    rw [← e] at g1
    have e1 : ((2 ^ 54 : ℕ) : ℝ) * 2 ^ (B - 1 - 53) = 2 ^ B := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        show ((54 : ℕ) : ℤ) + (B - 1 - 53) = B by push_cast; ring]
    have e0 : ((2 ^ 54 - 1 : ℕ) : ℝ) * 2 ^ (B - 1 - 53) = 2 ^ B - 2 ^ (B - 54) := by
      rw [Nat.cast_sub (by norm_num), sub_mul, e1, Nat.cast_one, one_mul,
        show B - 1 - 53 = B - 54 by ring]
    have hu : (2 : ℝ) ^ (53 : ℤ) ≤ 2 ^ (B - 54) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have n3 : (1 : ℝ) < 2 ^ (53 : ℤ) := by norm_num
    have h3 : (2 : ℝ) ^ B ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine ok_cell (by omega) (by rw [g0, e0]; linarith only [h1, hu, n3])
      (by rw [g1, e1]; exact h2) (lt_of_lt_of_le h2 (htop ▸ h3))

/-- The other mantissas: `1/a` is `u·r/M` above the point `q` and as far below `q + 1`. -/
private theorem tiny_other {neg : Bool} {G a : ℝ} {M p : ℕ} {e B : ℤ} (hM0 : 0 < M)
    (hp : 2 ^ p < M) (hp1 : M < 2 ^ (p + 1)) (hp52 : p ≤ 52) (hB : 106 ≤ B)
    (hBe : B = -e - (p : ℤ) - 1) (ha : a = M * 2 ^ e) (hax : a < 2 ^ (-106 : ℤ))
    (hq : ¬M ∣ 2 ^ (p + 54))
    (hpos : neg = false → 1 / a - 2 / 3 ≤ G ∧ G < 1 / a)
    (hneg : neg = true → 1 / a < G ∧ G ≤ 1 / (a * (1 - a))) :
    TgCellOK G (if 1024 ≤ B then 2047 * 2 ^ 53
      else (B + 1022).toNat * 2 ^ 53 + 2 ^ (p + 54) / M) := by
  have ha0 : 0 < a := by
    rw [ha]; exact mul_pos (by exact_mod_cast hM0) (zpow_pos (by norm_num) _)
  set q := 2 ^ (p + 54) / M with hqd
  set r := 2 ^ (p + 54) % M with hrd
  have hqr : q * M + r = 2 ^ (p + 54) := by rw [mul_comm]; exact Nat.div_add_mod _ _
  have hr0 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hq
    · exact h
  have hrM : r < M := Nat.mod_lt _ hM0
  set u : ℝ := 2 ^ (B - 53) with hu
  have hu0 : 0 < u := zpow_pos (by norm_num) _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hinv : 1 / a = u * 2 ^ (p + 54) / M := by
    rw [ha, hu, ← zpow_natCast (2 : ℝ) (p + 54), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show B - 53 + ((p + 54 : ℕ) : ℤ) = -e by rw [hBe]; push_cast; ring, zpow_neg]
    field_simp
  have hsplit : 1 / a = (q : ℝ) * u + u * r / M := by
    have h : ((q : ℝ) * M + r) = 2 ^ (p + 54) := by exact_mod_cast hqr
    rw [hinv, ← h]; field_simp
  have huM : u / M ≤ u * r / M := by
    refine div_le_div_of_nonneg_right ?_ hMr.le
    exact le_mul_of_one_le_right hu0.le (by exact_mod_cast hr0)
  have huM2 : u * r / M ≤ u - u / M := by
    have h1 : (r : ℝ) + 1 ≤ M := by exact_mod_cast hrM
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hMr]
    have := mul_le_mul_of_nonneg_left h1 hu0.le
    linarith only [this]
  -- `u/M = 1/(a·2^(p+54))`
  have hk : u / M = 1 / (a * 2 ^ (p + 54)) := by
    have h := hinv
    field_simp at h
    rw [div_eq_div_iff hMr.ne' (mul_pos ha0 (by positivity)).ne']
    linear_combination (-1 : ℝ) * h
  have hak : a * (2 ^ (p + 54) + 1) < 1 := by
    rcases Nat.lt_or_ge p 52 with h | h
    · have h1 : (2 : ℝ) ^ (p + 54) + 1 ≤ 2 ^ 106 := by
        have h2 : (2 : ℝ) ^ (p + 54) ≤ 2 ^ 105 := pow_le_pow_right₀ (by norm_num) (by omega)
        have n : (2 : ℝ) ^ 105 + 1 ≤ 2 ^ 106 := by norm_num
        linarith only [h2, n]
      have h3 := mul_lt_mul_of_pos_right hax (by positivity : (0 : ℝ) < 2 ^ 106)
      have n : (2 : ℝ) ^ (-106 : ℤ) * 2 ^ 106 = 1 := by norm_num
      have h4 := mul_le_mul_of_nonneg_left h1 ha0.le
      linarith only [h3, h4, n]
    · have h52 : p = 52 := by omega
      have he : e ≤ -159 := by
        by_contra hc
        have h1 : (2 : ℝ) ^ 52 ≤ (M : ℝ) := by
          exact_mod_cast (h52 ▸ hp.le : 2 ^ 52 ≤ M)
        have h2 : (2 : ℝ) ^ (-158 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h3 := mul_le_mul h1 h2 (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le hMr.le
        have n : (2 : ℝ) ^ 52 * 2 ^ (-158 : ℤ) = 2 ^ (-106 : ℤ) := by norm_num
        rw [← ha, n] at h3
        exact absurd hax (not_lt.2 h3)
      have h1 : (M : ℝ) ≤ 2 ^ 53 - 1 := by
        have h2 : M + 1 ≤ 2 ^ 53 := by rw [h52] at hp1; omega
        have h3 : (M : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast h2
        linarith only [h3]
      have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-159 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he
      have n1 : (0 : ℝ) ≤ 2 ^ 53 - 1 := by norm_num
      have h3 := mul_le_mul h1 h2 (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le n1
      rw [← ha] at h3
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 ^ (p + 54) + 1)
      have n : (2 ^ 53 - 1) * (2 : ℝ) ^ (-159 : ℤ) * (2 ^ (52 + 54) + 1) < 1 := by norm_num
      rw [h52] at h4 ⊢
      exact lt_of_le_of_lt h4 n
  have ha1 : a ≤ 1 / 4 := by
    have n : (2 : ℝ) ^ (-106 : ℤ) ≤ 1 / 4 := by norm_num
    exact le_trans hax.le n
  have h1a : (0 : ℝ) < 1 - a := by linarith only [ha1]
  -- `1 < u/M` and `1/a(1-a) - 1/a = 1/(1-a) < u/M`
  have hbig : 1 / (1 - a) < u / M := by
    rw [hk, div_lt_div_iff₀ h1a (by positivity)]
    linarith only [hak]
  have hone : 1 ≤ 1 / (1 - a) := by
    rw [le_div_iff₀ h1a]; linarith only [ha0]
  have hposl : neg = false → (q : ℝ) * u < G ∧ G < ((q : ℝ) + 1) * u := by
    intro h
    obtain ⟨g1, g2⟩ := hpos h
    have n : (0 : ℝ) ≤ u / M := div_nonneg hu0.le hMr.le
    constructor
    · linarith only [g1, hsplit, huM, hbig, hone]
    · linarith only [g2, hsplit, huM2, n]
  have hnegl : neg = true → (q : ℝ) * u < G ∧ G < ((q : ℝ) + 1) * u := by
    intro h
    obtain ⟨g1, g2⟩ := hneg h
    have e2 : 1 / (a * (1 - a)) = 1 / a + 1 / (1 - a) := by
      field_simp; ring
    have n : (0 : ℝ) < u / M := div_pos hu0 hMr
    have n2 : (0 : ℝ) ≤ u * r / M := div_nonneg (mul_nonneg hu0.le (Nat.cast_nonneg _)) hMr.le
    constructor
    · have h3 : 0 < u * r / M := lt_of_lt_of_le n huM
      linarith only [g1, hsplit, h3]
    · linarith only [g2, e2, hsplit, huM2, hbig]
  have hG : (q : ℝ) * u < G ∧ G < ((q : ℝ) + 1) * u := by
    cases neg
    · exact hposl rfl
    · exact hnegl rfl
  have hq53 : 2 ^ 53 ≤ q := by
    rw [hqd, Nat.le_div_iff_mul_le hM0]
    have h1 := Nat.mul_le_mul_left (2 ^ 53) hp1.le
    rw [← pow_add, show 53 + (p + 1) = p + 54 by omega] at h1
    exact h1
  have hq54 : q < 2 ^ 54 := by
    rw [hqd, Nat.div_lt_iff_lt_mul hM0]
    have h1 := Nat.mul_lt_mul_of_pos_left hp (by positivity : 0 < 2 ^ 54)
    rwa [← pow_add, add_comm 54 p] at h1
  by_cases hov : 1024 ≤ B
  · rw [ite_eq_left hov]
    refine ok_over ?_
    have h1 : (2 : ℝ) ^ (971 : ℤ) ≤ u := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ 53 ≤ (q : ℝ) := by exact_mod_cast hq53
    have h3 := mul_le_mul h2 h1 (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le (Nat.cast_nonneg _)
    have n : (2 : ℝ) ^ 53 * 2 ^ (971 : ℤ) = 2 ^ 1024 := by norm_num
    linarith only [h3, n, hG.1]
  rw [ite_eq_right hov]
  have g0 := g54_binade (B := B) (b := q) (by omega) hq53 hq54.le
  have g1 := g54_binade (B := B) (b := q + 1) (by omega) (by omega) (by omega)
  rw [← add_assoc, Nat.cast_add, Nat.cast_one] at g1
  refine ok_cell (by omega) (by rw [g0]; exact hG.1) (by rw [g1]; exact hG.2) ?_
  have h1 : (q : ℝ) + 1 ≤ 2 ^ 54 := by exact_mod_cast hq54
  have h2 : u ≤ 2 ^ (970 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 := mul_le_mul h1 h2 hu0.le (by positivity : (0 : ℝ) ≤ 2 ^ 54)
  have n : (2 : ℝ) ^ 54 * 2 ^ (970 : ℤ) = 2 ^ 1024 := by norm_num
  linarith only [hG.2, h3, n]

/-- **The tiny inputs**: for `0 < |x| < 2^-106` and `x = ±M·2^e`, `tgTiny` is the cell of
`|Γ(x)|`. -/
theorem tgTiny_spec {neg : Bool} {M : ℕ} {e : ℤ} (hM0 : 0 < M) (hM : M < 2 ^ 53)
    (hx : (M : ℝ) * 2 ^ e < 2 ^ (-106 : ℤ)) :
    let x : ℝ := (if neg then -1 else 1) * M * 2 ^ e
    (|Real.Gamma x| < 2 ^ 1024 →
      F64.g54 (tgTiny neg M e) < |Real.Gamma x| ∧ |Real.Gamma x| < F64.g54 (tgTiny neg M e + 1)) ∧
    (2 ^ 1024 ≤ |Real.Gamma x| ↔ tgTiny neg M e = 2047 * 2 ^ 53) := by
  intro x
  show TgCellOK |Real.Gamma x| (tgTiny neg M e)
  set p := Nat.log2 M with hpd
  set a : ℝ := M * 2 ^ e with ha
  have ha0 : 0 < a := mul_pos (by exact_mod_cast hM0) (zpow_pos (by norm_num) _)
  have ha1 : a ≤ 1 / 4 := by
    have n : (2 : ℝ) ^ (-106 : ℤ) ≤ 1 / 4 := by norm_num
    exact le_trans hx.le n
  have hxa : x = if neg then -a else a := by
    show (if neg then (-1 : ℝ) else 1) * M * 2 ^ e = _
    cases neg <;> simp [ha]
  have hpos : neg = false → 1 / a - 2 / 3 ≤ |Real.Gamma x| ∧ |Real.Gamma x| < 1 / a := by
    intro h
    rw [hxa, h, ite_eq_right (by decide)]
    have g := gamma_tiny_pos ha0 ha1
    rw [abs_of_pos (Real.Gamma_pos_of_pos ha0)]
    exact g
  have hneg : neg = true → 1 / a < |Real.Gamma x| ∧ |Real.Gamma x| ≤ 1 / (a * (1 - a)) := by
    intro h
    rw [hxa, h, ite_eq_left rfl]
    exact gamma_tiny_neg ha0 ha1
  have hp1 : 2 ^ p ≤ M := Nat.log2_self_le (by omega)
  have hp2 : M < 2 ^ (p + 1) := Nat.lt_log2_self
  have hp52 : p ≤ 52 := by
    have := (Nat.log2_lt (by omega : M ≠ 0)).2 hM
    omega
  -- `2^(p + e) ≤ a < 2^-106`
  have hpe : (p : ℤ) + e < -106 := by
    have h1 : (2 : ℝ) ^ (p : ℤ) ≤ (M : ℝ) := by exact_mod_cast hp1
    have h2 := mul_le_mul_of_nonneg_right h1 (zpow_pos (by norm_num : (0 : ℝ) < 2) e).le
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← ha] at h2
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt h2 hx)
  have hdef : tgTiny neg M e =
      if M = 2 ^ p then
        if 1024 < -e - (p : ℤ) then 2047 * 2 ^ 53
        else ((-e - (p : ℤ) + 1022) * 2 ^ 53 + 2 ^ 53).toNat - (if neg then 0 else 1)
      else
        if 1024 ≤ -e - (p : ℤ) - 1 then 2047 * 2 ^ 53
        else (-e - (p : ℤ) - 1 + 1022).toNat * 2 ^ 53 + 2 ^ (p + 54) / M := rfl
  rw [hdef]
  by_cases h2 : M = 2 ^ p
  · rw [ite_eq_left h2]
    have hinv : 1 / a = 2 ^ (-e - (p : ℤ)) := by
      have h3 : a = 2 ^ ((p : ℤ) + e) := by
        rw [ha, h2, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, Nat.cast_pow,
          Nat.cast_ofNat]
      rw [h3, one_div, ← zpow_neg, neg_add']
      congr 1; ring
    refine tiny_pow2 (by omega) (fun h => hinv ▸ hpos h) (fun h => ?_)
    obtain ⟨g1, g2⟩ := hneg h
    refine ⟨hinv ▸ g1, le_trans g2 ?_⟩
    have h1a : (0 : ℝ) < 1 - a := by linarith only [ha1]
    have e2 : 1 / (a * (1 - a)) = 1 / a + 1 / (1 - a) := by
      field_simp; ring
    have h3 : 1 / (1 - a) ≤ 2 := by
      rw [div_le_iff₀ h1a]; linarith only [ha1]
    rw [e2, hinv]
    exact add_le_add le_rfl h3
  · rw [ite_eq_right h2]
    have hp : 2 ^ p < M := lt_of_le_of_ne hp1 (Ne.symm h2)
    refine tiny_other hM0 hp hp2 hp52 (by omega) rfl ha hx (fun h => ?_) hpos hneg
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
    apply h2
    have : p = k := by rw [hpd, hk, Nat.log2_two_pow]
    rw [this, hk]

end Mathri.Tgamma
