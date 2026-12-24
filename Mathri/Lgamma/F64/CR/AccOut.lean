/-
The output cell of the accurate path of `lgamma`: `lgOut_spec`, `lgOut_ne_und`.

`g54_lt_of_near` and `lt_g54_of_near` are the general step: an approximation `w` closer to `G` than
any point of the grid lies on the same side of every point as `G`.
-/
module

public import Mathri.Lgamma.F64.CR.Acc
import Mathri.F64.CellRound

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- A grid point at or below an approximation `w` of `G` closer than the grid lies below `G`. -/
theorem g54_lt_of_near {w G : ℝ} {m : ℕ} (hd : |w - G| < |g54 m - G|) (h : g54 m ≤ w) :
    g54 m < G := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : |g54 m - G| = g54 m - G := abs_of_nonneg (by linarith only [hc])
  have h2 := le_abs_self (w - G)
  linarith only [hd, h1, h2, h]

/-- A grid point above an approximation `w` of `G` closer than the grid lies above `G`. -/
theorem lt_g54_of_near {w G : ℝ} {m : ℕ} (hd : |w - G| < |g54 m - G|) (h : w < g54 m) :
    G < g54 m := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : |g54 m - G| = G - g54 m := by
    rw [abs_sub_comm]
    exact abs_of_nonneg (by linarith only [hc])
  have h2 := neg_le_abs (w - G)
  linarith only [hd, h1, h2, h]

/-- The overflow threshold is the grid point `2047·2^53`. -/
theorem g54_ovf : g54 (2047 * 2 ^ 53) = 2 ^ (1024 : ℤ) := by
  have h := g54_pt (K := 2046) (b := 2 ^ 54) (by norm_num) (by norm_num) le_rfl
  rw [show 2046 * 2 ^ 53 + (2 ^ 54 - 2 ^ 53) = 2047 * 2 ^ 53 by norm_num] at h
  rw [h, show ((2 ^ 54 : ℕ) : ℝ) = (2 : ℝ) ^ (54 : ℤ) by norm_num,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-- The point `b·2^(B-53)` of the binade `B`, `b ∈ [2^53, 2^54]`. -/
theorem g54_binade {B : ℤ} {b : ℕ} (hB : -1022 ≤ B) (h1 : 2 ^ 53 ≤ b) (h2 : b ≤ 2 ^ 54) :
    g54 ((B + 1022).toNat * 2 ^ 53 + b) = b * 2 ^ (B - 53) := by
  have h := g54_pt (K := (B + 1023).toNat) (b := b) (by omega) h1 h2
  have e : (B + 1023).toNat = (B + 1022).toNat + 1 := by omega
  rw [e] at h
  rw [show ((B + 1022).toNat + 1) * 2 ^ 53 + (b - 2 ^ 53) = (B + 1022).toNat * 2 ^ 53 + b by
    omega] at h
  rw [h]
  congr 2
  omega

/-- The bracket of `a·c` when the margin does not cross a grid point of spacing `H·c`. -/
private theorem lg_bracket {a δ H lo : ℕ} (hH : 0 < H) (hlo : lo = (a - δ) / H)
    (hhi : (a + δ) / H = lo) : lo * H ≤ a ∧ a < (lo + 1) * H := by
  refine ⟨?_, ?_⟩
  · rw [hlo]
    exact le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
  · have h1 : a + δ < (lo + 1) * H := by
      rw [← hhi, add_mul, one_mul]
      exact Nat.lt_div_mul_add hH
    omega

/-- The bounds of `|V|` in units of the binade. -/
private theorem lg_abs_bounds {a p : ℕ} (hp : p = Nat.log2 a) (ha : 0 < a) :
    2 ^ p ≤ a ∧ a < 2 ^ (p + 1) := by
  subst hp
  exact ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

/-- The value of `|V|·2^(E-192)` is `a·c`, `c = 2^(E-192)`. -/
private theorem lg_near {V : ℤ} {E : ℕ} {L : ℝ}
    (hV : |(V : ℝ) * 2 ^ (E : ℤ) / 2 ^ 192 - L| ≤ |L| / 2 ^ 124) :
    |(V.natAbs : ℝ) * 2 ^ ((E : ℤ) - 192) - (|L|)| ≤ |L| / 2 ^ 124 := by
  have e : (V : ℝ) * 2 ^ (E : ℤ) / 2 ^ 192 = (V : ℝ) * 2 ^ ((E : ℤ) - 192) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), mul_div_assoc]
    rfl
  have e2 : |(V : ℝ) * 2 ^ ((E : ℤ) - 192)| = (V.natAbs : ℝ) * 2 ^ ((E : ℤ) - 192) := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _), Nat.cast_natAbs,
      Int.cast_abs]
  rw [← e2, ← e]
  exact le_trans (abs_abs_sub_abs_le_abs_sub _ _) hV

/-- **The output**: `lgOut` is `und` or the cell of `|log |Γ(x)||`, given `lgL_spec`'s bound and
the TMD axiom's distance `2^-122` from the grid. -/
theorem lgOut_spec {V : ℤ} {E : ℕ} {L : ℝ}
    (hV : |(V : ℝ) * 2 ^ (E : ℤ) / 2 ^ 192 - L| ≤ |L| / 2 ^ 124)
    (htmd : ∀ n : ℕ, |L| / 2 ^ 122 < abs (F64.g54 n - |L|)) (hn : lgOut V E ≠ und) :
    (|L| < 2 ^ 1024 → F64.g54 (lgOut V E) < |L| ∧ |L| < F64.g54 (lgOut V E + 1)) ∧
    (2 ^ 1024 ≤ |L| ↔ lgOut V E = 2047 * 2 ^ 53) := by
  have hnear := lg_near hV
  set a := V.natAbs with had
  set p := Nat.log2 a with hpd
  set c : ℝ := 2 ^ ((E : ℤ) - 192) with hcd
  have hc0 : 0 < c := zpow_pos (by norm_num) _
  have hd : ∀ m : ℕ, |(a : ℝ) * c - (|L|)| < abs (F64.g54 m - |L|) := by
    intro m
    have h1 : |L| / 2 ^ 124 ≤ |L| / 2 ^ 122 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)
    exact lt_of_le_of_lt (le_trans hnear h1) (htmd m)
  have hdef : lgOut V E =
      if p < 124 then und
      else if 1024 ≤ (p : ℤ) + E - 192 then 2047 * 2 ^ 53
      else if (a + 2 ^ (p - 124)) / 2 ^ (p - 53) ≠ (a - 2 ^ (p - 124)) / 2 ^ (p - 53) then und
      else ((p : ℤ) + E - 192 + 1022).toNat * 2 ^ 53 + (a - 2 ^ (p - 124)) / 2 ^ (p - 53) := rfl
  set B : ℤ := (p : ℤ) + E - 192 with hBd
  rw [hdef] at hn ⊢
  have hp : ¬ p < 124 := fun h => hn (by rw [ite_eq_left h])
  rw [ite_eq_right hp] at hn ⊢
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (show p < 124 by rw [hpd, h]; decide) hp
    · exact h
  obtain ⟨ha1, ha2⟩ := lg_abs_bounds hpd ha0
  by_cases hov : 1024 ≤ B
  · rw [ite_eq_left hov]
    have hge : F64.g54 (2047 * 2 ^ 53) ≤ (a : ℝ) * c := by
      rw [g54_ovf]
      have h1 : (2 : ℝ) ^ (p : ℤ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have h2 : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ B := zpow_le_zpow_right₀ (by norm_num) hov
      have h3 : (2 : ℝ) ^ B = 2 ^ (p : ℤ) * c := by
        rw [hcd, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
      exact le_trans h2 (h3 ▸ mul_le_mul_of_nonneg_right h1 hc0.le)
    have hL := g54_lt_of_near (hd _) hge
    rw [g54_ovf] at hL
    refine ⟨fun h => absurd h (not_lt.2 (by exact_mod_cast hL.le)), fun _ => rfl, fun _ => ?_⟩
    exact_mod_cast hL.le
  rw [ite_eq_right hov] at hn ⊢
  have hhl : (a + 2 ^ (p - 124)) / 2 ^ (p - 53) = (a - 2 ^ (p - 124)) / 2 ^ (p - 53) := by
    by_contra h
    exact hn (by rw [ite_eq_left h])
  rw [ite_eq_right (fun h => h hhl)]
  set lo := (a - 2 ^ (p - 124)) / 2 ^ (p - 53) with hlod
  set H := 2 ^ (p - 53) with hHd
  have hH0 : 0 < H := by positivity
  obtain ⟨hb1, hb2⟩ := lg_bracket hH0 hlod hhl
  have hHp : H * 2 ^ 53 = 2 ^ p := by
    rw [hHd, ← pow_add]
    congr 1
    omega
  have hlo53 : 2 ^ 53 ≤ lo := by
    rw [← hhl]
    rw [Nat.le_div_iff_mul_le hH0]
    exact le_trans (by omega : 2 ^ 53 * H ≤ a) (Nat.le_add_right _ _)
  have hlo54 : lo < 2 ^ 54 := by
    have h1 : lo * H < 2 ^ 54 * H := by
      have : 2 ^ (p + 1) = 2 ^ 54 * H := by
        rw [hHd, ← pow_add]
        congr 1
        omega
      omega
    exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
  have hscale : (H : ℝ) * c = 2 ^ (B - 53) := by
    rw [hHd, hcd]
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  have hB : -1022 ≤ B := by omega
  have g0 := g54_binade (B := B) (b := lo) hB hlo53 hlo54.le
  have g1 := g54_binade (B := B) (b := lo + 1) hB (by omega) (by omega)
  rw [← add_assoc] at g1
  set n := (B + 1022).toNat * 2 ^ 53 + lo with hnd
  have hlow : F64.g54 n ≤ (a : ℝ) * c := by
    rw [g0, ← hscale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb1) hc0.le
  have hupp : (a : ℝ) * c < F64.g54 (n + 1) := by
    rw [g1, ← hscale, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hb2) hc0
  have hL0 := g54_lt_of_near (hd _) hlow
  have hL1 := lt_g54_of_near (hd _) hupp
  have htop : F64.g54 (n + 1) ≤ 2 ^ (1024 : ℤ) := by
    rw [g1]
    have h1 : ((lo + 1 : ℕ) : ℝ) ≤ 2 ^ (54 : ℤ) := by exact_mod_cast (show lo + 1 ≤ 2 ^ 54 by omega)
    have h2 := mul_le_mul_of_nonneg_right h1
      (zpow_pos (by norm_num : (0 : ℝ) < 2) (B - 53)).le
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h2
    exact le_trans h2 (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hLt : |L| < 2 ^ (1024 : ℤ) := lt_of_lt_of_le hL1 htop
  refine ⟨fun _ => ⟨hL0, hL1⟩, fun h => absurd hLt (not_lt.2 (by exact_mod_cast h)), fun h => ?_⟩
  have h1 : n < 2047 * 2 ^ 53 := by
    have : (B + 1022).toNat ≤ 2045 := by omega
    omega
  omega

/-- **The accurate path of `lgamma` decides**: with the TMD axiom's distance, `lgOut` is not `und`
when `|L| ≥ 2^-60` (`p0`'s lower bound) and, above `E = 0`, `|V| ≥ 2^124`. -/
theorem lgOut_ne_und {V : ℤ} {E : ℕ} {L : ℝ}
    (hV : |(V : ℝ) * 2 ^ (E : ℤ) / 2 ^ 192 - L| ≤ |L| / 2 ^ 124)
    (htmd : ∀ n : ℕ, |L| / 2 ^ 122 < abs (F64.g54 n - |L|)) (hL : 1 / 2 ^ 60 ≤ |L|)
    (hE : E ≠ 0 → 2 ^ 124 ≤ V.natAbs) : lgOut V E ≠ und := by
  have hnear := lg_near hV
  set a := V.natAbs with had
  set p := Nat.log2 a with hpd
  set c : ℝ := 2 ^ ((E : ℤ) - 192) with hcd
  have hc0 : 0 < c := zpow_pos (by norm_num) _
  have hL0 : 0 < |L| := lt_of_lt_of_le (by positivity) hL
  have ha124 : 2 ^ 124 ≤ a := by
    by_cases hE0 : E = 0
    · subst hE0
      have h1 := (abs_le.1 hnear).1
      have h2 : |L| / 2 ^ 124 ≤ |L| / 2 :=
        div_le_div_of_nonneg_left hL0.le (by positivity) (by norm_num)
      have hc : c = 1 / 2 ^ 192 := by
        rw [hcd]
        norm_num
      have h3 : (2 : ℝ) ^ 124 / 2 ^ 192 ≤ 1 / 2 ^ 60 / 2 := by norm_num
      have h4 : (2 : ℝ) ^ 124 / 2 ^ 192 ≤ (a : ℝ) / 2 ^ 192 := by
        rw [hc, mul_one_div] at h1
        linarith only [h1, h2, h3, hL]
      have h5 := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 192)).1 h4
      exact_mod_cast h5
    · exact hE hE0
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha124
  have hp : ¬ p < 124 := by
    rw [not_lt, hpd, Nat.le_log2 (by omega)]
    exact ha124
  obtain ⟨ha1, ha2⟩ := lg_abs_bounds hpd ha0
  have hdef : lgOut V E =
      if p < 124 then und
      else if 1024 ≤ (p : ℤ) + E - 192 then 2047 * 2 ^ 53
      else if (a + 2 ^ (p - 124)) / 2 ^ (p - 53) ≠ (a - 2 ^ (p - 124)) / 2 ^ (p - 53) then und
      else ((p : ℤ) + E - 192 + 1022).toNat * 2 ^ 53 + (a - 2 ^ (p - 124)) / 2 ^ (p - 53) := rfl
  set B : ℤ := (p : ℤ) + E - 192 with hBd
  have hund : (2 : ℕ) ^ 64 - 1 = und := rfl
  rw [hdef, ite_eq_right hp]
  by_cases hov : 1024 ≤ B
  · rw [ite_eq_left hov]
    decide
  rw [ite_eq_right hov]
  set lo := (a - 2 ^ (p - 124)) / 2 ^ (p - 53) with hlod
  set hi := (a + 2 ^ (p - 124)) / 2 ^ (p - 53) with hhid
  set H := 2 ^ (p - 53) with hHd
  set δ := 2 ^ (p - 124) with hδd
  have hH0 : 0 < H := by positivity
  have hHp : H * 2 ^ 53 = 2 ^ p := by
    rw [hHd, ← pow_add]
    congr 1
    omega
  have hδp : δ * 2 ^ 124 = 2 ^ p := by
    rw [hδd, ← pow_add]
    congr 1
    omega
  have hδH : δ ≤ H := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hhl : hi = lo
  · rw [ite_eq_right (fun h => h hhl)]
    have h1 : lo < 2 ^ 54 := by
      have h3 : 2 ^ (p + 1) = 2 ^ 54 * H := by
        rw [hHd, ← pow_add]
        congr 1
        omega
      rw [hlod, Nat.div_lt_iff_lt_mul hH0]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (h3 ▸ ha2)
    have h2 : (B + 1022).toNat ≤ 2045 := by omega
    unfold und
    omega
  exfalso
  have hlohi : lo < hi :=
    lt_of_le_of_ne (Nat.div_le_div_right (by omega)) (Ne.symm hhl)
  have hhiH : hi * H ≤ a + δ := Nat.div_mul_le_self _ _
  have hloH : a - δ < hi * H := by
    have h1 : a - δ < (lo + 1) * H := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hH0
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hlohi)
  have hhi53 : 2 ^ 53 ≤ hi := by
    rw [hhid, Nat.le_div_iff_mul_le hH0]
    exact le_trans (by omega : 2 ^ 53 * H ≤ a) (Nat.le_add_right _ _)
  have hhi54 : hi ≤ 2 ^ 54 := by
    have h2 : 2 ^ (p + 1) = 2 ^ 54 * H := by
      rw [hHd, ← pow_add]
      congr 1
      omega
    have h1 : hi * H < (2 ^ 54 + 1) * H := by
      have : δ ≤ H := hδH
      rw [add_mul, one_mul]
      omega
    exact Nat.lt_succ_iff.1 (lt_of_mul_lt_mul_right h1 (Nat.zero_le _))
  have hscale : (H : ℝ) * c = 2 ^ (B - 53) := by
    rw [hHd, hcd]
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  have g0 := g54_binade (B := B) (b := hi) (by omega) hhi53 hhi54
  set n := (B + 1022).toNat * 2 ^ 53 + hi with hnd
  have hg : F64.g54 n = ((hi * H : ℕ) : ℝ) * c := by
    rw [g0, ← hscale, ← mul_assoc]
    push_cast
    ring
  have hδr : (δ : ℝ) * c ≤ (a : ℝ) * c / 2 ^ 124 := by
    have h1 : δ * 2 ^ 124 ≤ a := hδp ▸ ha1
    have h2 : (δ : ℝ) * 2 ^ 124 ≤ a := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right h2 hc0.le
    rw [le_div_iff₀ (by positivity)]
    linarith only [h3]
  have hgw : |F64.g54 n - (a : ℝ) * c| ≤ δ * c := by
    rw [hg, ← sub_mul, abs_mul, abs_of_pos hc0]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hc0.le
    · have h1 : a ≤ hi * H + δ := by omega
      have h2 : (a : ℝ) ≤ ((hi * H : ℕ) : ℝ) + δ := by exact_mod_cast h1
      linarith only [h2]
    · have h2 : ((hi * H : ℕ) : ℝ) ≤ a + δ := by exact_mod_cast hhiH
      linarith only [h2]
  have hac : (a : ℝ) * c ≤ |L| + |L| / 2 ^ 124 := by
    have := (abs_le.1 hnear).2
    linarith only [this]
  have htri : |F64.g54 n - (|L|)| ≤ δ * c + |L| / 2 ^ 124 :=
    le_trans (abs_sub_le _ ((a : ℝ) * c) _) (add_le_add hgw hnear)
  have h4 : |L| / 2 ^ 122 < δ * c + |L| / 2 ^ 124 := lt_of_lt_of_le (htmd n) htri
  have h5 : (a : ℝ) * c / 2 ^ 124 ≤ (|L| + |L| / 2 ^ 124) / 2 ^ 124 :=
    div_le_div_of_nonneg_right hac (by positivity)
  have h6 : |L| / 2 ^ 124 ≤ |L| :=
    div_le_self hL0.le (by norm_num)
  have h7 : (|L| + |L| / 2 ^ 124) / 2 ^ 124 ≤ 2 * |L| / 2 ^ 124 :=
    div_le_div_of_nonneg_right (by linarith only [h6]) (by positivity)
  have h8 : |L| / 2 ^ 122 = 4 * (|L| / 2 ^ 124) := by ring
  have h9 : 2 * |L| / 2 ^ 124 = 2 * (|L| / 2 ^ 124) := by ring
  have h10 : 0 < |L| / 2 ^ 124 := by positivity
  linarith only [h4, h5, h7, h8, h9, h10, hδr]

end Mathri.Lgamma
