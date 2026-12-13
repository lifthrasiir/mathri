/-
The output side of the table-maker's dilemma of the binary32 `log` and `log2`, apart from the
lanes:

* `mid_of_ne`: if `V - b` and `V + b` round apart, a midpoint of the grid of `V`'s binade lies
  within `b` of `V`.
* `exp_near`, `margin_bound`, `margin_of`: then `v` lies within the margin `(64c + 1)·2^(KB-58)` of
  the exponential of that midpoint.
* `abs_log_ge`: `|log v| ≥ 2^-24` for a binary32 `v ≠ 1`.
* `word_of_val`, `word_of_near`, `val_lt_128`: the word of a positive binary32 (normal, or the point
  of `nearS`), and the range of all.
-/
module

public import Mathri.F32.ScalePt
public import Mathri.Log.F32.CR.TMDCell
public import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Log.F32.CR

open Mathri.F32 Mathri.LaneGeo FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4000

/-! ## The midpoint near `|log v|` -/

/-- **If `V - b` and `V + b` round apart**, a midpoint `(2^24 + 2i + 1)·2^(KB-24)` of the binade
`2^KB` of `V` lies within `b` of `V`. -/
theorem mid_of_ne {V b : ℝ} {KB : ℤ} (hKB : -125 ≤ KB) (h1 : (2 : ℝ) ^ KB ≤ V)
    (h2 : V < 2 ^ (KB + 1)) (hb0 : 0 ≤ b) (hb : b ≤ V / 2 ^ 30)
    (hne : Model.roundAt fmt (V - b) ≠ Model.roundAt fmt (V + b)) :
    ∃ i : ℕ, i < 2 ^ 23 ∧ |V - (2 ^ 24 + 2 * i + 1) * 2 ^ (KB - 24)| ≤ b := by
  by_contra hno
  push Not at hno
  apply hne
  set u : ℝ := 2 ^ (KB - 23) with hu
  have hu0 : 0 < u := two_zpow_pos' _
  have hU : ulpE KB = KB - 23 := by unfold ulpE; omega
  have hKB : (2 : ℝ) ^ KB = 2 ^ 23 * u := by
    rw [hu, show KB = 23 + (KB - 23) by ring, zpow_add₀ (by norm_num)]; norm_num
  have hKB1 : (2 : ℝ) ^ (KB + 1) = 2 ^ 24 * u := by rw [zpow_add_one₀ (by norm_num), hKB]; ring
  have hmid : ∀ i : ℕ, (2 ^ 24 + 2 * (i : ℝ) + 1) * 2 ^ (KB - 24) = (2 ^ 23 + i + 1 / 2) * u := by
    intro i
    rw [hu, show KB - 23 = KB - 24 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  -- `b` is far below an ulp
  have hbu : 64 * b < u := by
    have : V < 2 ^ 30 * (u / 64) := by rw [hKB1] at h2; linarith only [h2]
    have : b < u / 64 := by
      rw [le_div_iff₀ (by norm_num)] at hb; nlinarith only [hb, this]
    linarith only [this]
  set t := V / u + 1 / 2
  set N := ⌊t⌋₊
  have ht0 : 0 ≤ t := add_nonneg (div_nonneg (le_trans (two_zpow_pos' _).le h1) hu0.le) (by norm_num)
  have hN1 : (N : ℝ) ≤ t := Nat.floor_le ht0
  have hN2 : t < N + 1 := Nat.lt_floor_add_one t
  have hVu : V = (t - 1 / 2) * u := by simp only [t]; field_simp; ring
  have hVlo : (N - 1 / 2) * u ≤ V := by rw [hVu]; nlinarith only [hN1, hu0]
  have hVhi : V < (N + 1 / 2) * u := by rw [hVu]; nlinarith only [hN2, hu0]
  have hNlo : 2 ^ 23 ≤ N := by
    have : (2 : ℝ) ^ 23 < N + 1 := by
      have : (2 ^ 23 * u : ℝ) < (N + 1 / 2) * u + u / 2 := by linarith only [hKB, h1, hVhi, hu0]
      nlinarith only [this, hu0]
    have : 2 ^ 23 < N + 1 := by exact_mod_cast this
    omega
  have hNhi : N ≤ 2 ^ 24 := by
    have : (N : ℝ) < 2 ^ 24 + 1 := by
      have : (N - 1 / 2) * u < 2 ^ 24 * u := by linarith only [hVlo, h2, hKB1]
      nlinarith only [this, hu0]
    have : N < 2 ^ 24 + 1 := by exact_mod_cast this
    omega
  -- `V + b` stays below the midpoint above
  have hup : V + b < (N + 1 / 2) * u := by
    rcases Nat.lt_or_ge N (2 ^ 24) with h | h
    · have := hno (N - 2 ^ 23) (by omega)
      rw [hmid, show ((N - 2 ^ 23 : ℕ) : ℝ) = N - 2 ^ 23 by rw [Nat.cast_sub hNlo]; norm_num,
        abs_sub_comm, abs_of_pos (by linarith only [hVhi])] at this
      linarith only [this]
    · have : (N : ℝ) = 2 ^ 24 := by exact_mod_cast le_antisymm hNhi h
      rw [this]; rw [hKB1] at h2; linarith only [h2, hbu, hu0]
  -- `V - b` stays above the midpoint below
  have hdn : (N - 1 / 2) * u < V - b := by
    rcases Nat.lt_or_ge (2 ^ 23) N with h | h
    · have := hno (N - 1 - 2 ^ 23) (by omega)
      rw [hmid, show ((N - 1 - 2 ^ 23 : ℕ) : ℝ) = N - 1 - 2 ^ 23 by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num] at this
      rw [abs_of_nonneg (by linarith only [hVlo])] at this
      linarith only [this]
    · have : (N : ℝ) = 2 ^ 23 := by exact_mod_cast le_antisymm h hNlo
      rw [this]; linarith only [h1, hKB, hbu, hu0]
  refine good_of_near (by omega) h1 (by rwa [show KB + 1 = KB + 1 by rfl]) hb0 hb (N := N) ?_
  intro z hz
  rw [hU, ← hu, abs_lt]
  rcases hz with rfl | rfl <;> constructor <;> linarith only [hup, hdn, hb0]

/-! ## The margin of a lane -/

/-- `|e^y - e^μ| ≤ e^μ·(b + b²)` for `|y - μ| ≤ b ≤ 1`. -/
theorem exp_near {y μ b : ℝ} (h : |y - μ| ≤ b) (hb : b ≤ 1) :
    |Real.exp y - Real.exp μ| ≤ Real.exp μ * (b + b ^ 2) := by
  have e : Real.exp y - Real.exp μ = Real.exp μ * (Real.exp (y - μ) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos μ)]
  gcongr
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := y - μ) (h.trans hb)
  have h2 : (y - μ) ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc |Real.exp (y - μ) - 1| = |(Real.exp (y - μ) - 1 - (y - μ)) + (y - μ)| := by ring_nf
    _ ≤ |Real.exp (y - μ) - 1 - (y - μ)| + |y - μ| := abs_add_le _ _
    _ ≤ b + b ^ 2 := by linarith only [h1, h2, h]

/-- The relative distance `b + b²` is within the lanes' margin `(64c + 1)·w/2^58` when
`b ≤ c·2^-53·V`, `V ≤ 2w + b`, `c ≤ 9` and `w ≤ 128`. -/
private theorem margin_bound {b V c w : ℝ} (hc0 : 0 ≤ c) (hc9 : c ≤ 9) (hw : 0 < w) (hw6 : w ≤ 128)
    (hb0 : 0 ≤ b) (hbV : b ≤ c / 2 ^ 53 * V) (hV : V ≤ 2 * w + b) :
    b + b ^ 2 ≤ (64 * c + 1) * w / 2 ^ 58 := by
  have hB : b * (2 ^ 53 - 9) ≤ 2 * c * w := by
    have : b * 2 ^ 53 ≤ c * V := by
      have := mul_le_mul_of_nonneg_right hbV (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      rwa [show c / 2 ^ 53 * V * 2 ^ 53 = c * V by field_simp] at this
    have : c * V ≤ c * (2 * w + b) := mul_le_mul_of_nonneg_left hV hc0
    have : c * b ≤ 9 * b := mul_le_mul_of_nonneg_right hc9 hb0
    nlinarith only [this, ‹b * 2 ^ 53 ≤ c * V›, ‹c * V ≤ c * (2 * w + b)›]
  have hcw : c * w ≤ 9 * 128 := mul_le_mul hc9 hw6 hw.le (by norm_num)
  have hsmall : b ≤ 1 / 2 ^ 41 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [hB, hcw, hb0]
  have hsq : b ^ 2 ≤ b / 2 ^ 41 := by
    rw [sq]; calc b * b ≤ b * (1 / 2 ^ 41) := mul_le_mul_of_nonneg_left hsmall hb0
      _ = b / 2 ^ 41 := by ring
  rw [le_div_iff₀ (by norm_num)]
  have key : 2 * c * (1 + 1 / 2 ^ 41) * 2 ^ 58 ≤ (64 * c + 1) * (2 ^ 53 - 9) := by
    nlinarith only [hc9, hc0]
  have : (b + b ^ 2) * (2 ^ 53 - 9) ≤ 2 * c * w * (1 + 1 / 2 ^ 41) := by
    have : (b + b ^ 2) * (2 ^ 53 - 9) ≤ b * (2 ^ 53 - 9) * (1 + 1 / 2 ^ 41) := by
      nlinarith only [hsq, hb0]
    nlinarith only [this, hB]
  nlinarith only [this, key, hw]

/-- `m·2^e = (m·2^(e-s))·2^s` for `s ≤ e`. -/
private theorem grid_int {m e s : ℤ} (h : s ≤ e) :
    (m : ℝ) * 2 ^ e = ((m * 2 ^ (e - s).toNat : ℤ) : ℝ) * 2 ^ s := by
  push_cast
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
  ring_nf

/-- `|log v| ≥ 2^-24` for a binary32 `v ≠ 1`: `v ≥ 1 + 2^-23` or `v ≤ 1 - 2^-24`. -/
theorem abs_log_ge {m e : ℤ} (he : -149 ≤ e) (hm : |m| < 2 ^ 24) {v : ℝ} (hv : v = m * 2 ^ e)
    (hv0 : 0 < v) (h1 : v ≠ 1) : 1 / 2 ^ 24 ≤ |Real.log v| := by
  have hm' := abs_lt.1 hm
  have hmr : (m : ℝ) < 2 ^ 24 := by exact_mod_cast hm'.2
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hle : v ≤ 1 - 1 / 2 ^ 24 := by
      rcases le_or_gt (-24) e with hs | hs
      · rw [hv, grid_int hs] at hlt ⊢
        set M := m * 2 ^ (e - -24).toNat
        have : (M : ℝ) < 2 ^ 24 := by
          norm_num at hlt ⊢; linarith only [hlt]
        have : M ≤ 2 ^ 24 - 1 := by
          have : M < 2 ^ 24 := by exact_mod_cast this
          omega
        have : (M : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast this
        norm_num; linarith only [this]
      · have hq : (2 : ℝ) ^ e ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : v ≤ 2 ^ 24 * 2 ^ (-25 : ℤ) := by
          rw [hv]; exact mul_le_mul hmr.le hq (zpow_pos (by norm_num) _).le (by norm_num)
        norm_num at this ⊢; linarith only [this]
    have := Real.log_le_sub_one_of_pos hv0
    rw [abs_of_neg (Real.log_neg hv0 hlt)]; linarith only [this, hle]
  · have hge : 1 + 1 / 2 ^ 23 ≤ v := by
      rcases le_or_gt (-23) e with hs | hs
      · rw [hv, grid_int hs] at hgt ⊢
        set M := m * 2 ^ (e - -23).toNat
        have : (2 : ℝ) ^ 23 < M := by norm_num at hgt ⊢; linarith only [hgt]
        have : 2 ^ 23 + 1 ≤ M := by
          have : 2 ^ 23 < M := by exact_mod_cast this
          omega
        have : (2 : ℝ) ^ 23 + 1 ≤ M := by exact_mod_cast this
        norm_num; linarith only [this]
      · exfalso
        have hq : (2 : ℝ) ^ e ≤ 2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : v < 2 ^ 24 * 2 ^ (-24 : ℤ) := by
          rw [hv]; exact mul_lt_mul_of_pos_right hmr (zpow_pos (by norm_num) _) |>.trans_le
            (mul_le_mul_of_nonneg_left hq (by norm_num))
        norm_num at this; linarith only [this, hgt]
    have := Real.one_sub_inv_le_log_of_pos hv0
    have hi : v⁻¹ ≤ 1 - 1 / 2 ^ 24 := by
      rw [inv_le_comm₀ hv0 (by norm_num)]
      exact le_trans (by norm_num) hge
    rw [abs_of_pos (Real.log_pos hgt)]; linarith only [this, hi]

/-- If `V - b` and `V + b` round apart for `V = |log v|`, the margin of the lane `e^(±μ)` holds `v`:
the midpoint `μ` and the room `b + b²`. -/
theorem margin_of {k : ℕ} {KB : ℤ} (hk : KB = k - 24) (hKB : KB ≤ 7) {V b : ℝ}
    (hK2 : V < 2 ^ (KB + 1)) (hb0 : 0 ≤ b)
    (hb : b ≤ (if k ≤ 19 then 9 else 4) / 2 ^ 53 * V) :
    b + b ^ 2 ≤ (logK k : ℝ) / 2 ^ (82 - k) := by
  have hw : (0 : ℝ) < 2 ^ KB := zpow_pos (by norm_num) _
  have hw6 : (2 : ℝ) ^ KB ≤ 128 := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hKB; norm_num at this; linarith only [this]
  have hV : V ≤ 2 * 2 ^ KB + b := by
    rw [zpow_add_one₀ (by norm_num)] at hK2; linarith only [hK2, hb0]
  have hc0 : (0 : ℝ) ≤ if k ≤ 19 then 9 else 4 := by split_ifs <;> norm_num
  have hc9 : (if k ≤ 19 then 9 else 4 : ℝ) ≤ 9 := by split_ifs <;> norm_num
  refine (margin_bound hc0 hc9 hw hw6 hb0 hb hV).trans (le_of_eq ?_)
  have e : (2 : ℝ) ^ KB / 2 ^ 58 = 1 / 2 ^ (82 - k) := by
    rw [hk, ← zpow_natCast (2 : ℝ) 58, ← zpow_sub₀ (by norm_num), one_div, ← zpow_natCast,
      ← zpow_neg]
    congr 1; rw [Nat.cast_sub (by omega)]; push_cast; omega
  rw [mul_div_assoc, e]; unfold logK; split_ifs <;> push_cast <;> ring

/-- `log v < n·log 2` below `2^n`. -/
theorem log_lt_two_pow {v : ℝ} {n : ℕ} (h0 : 0 < v) (h : v < 2 ^ n) :
    Real.log v < n * Real.log 2 := by
  have := Real.log_lt_log h0 h; rwa [Real.log_pow] at this

/-- Two normal significands with their scales: `A·2^a = B·2^b` only for `a = b`, `A = B`. -/
private theorem mant_eq {A B : ℕ} {a b : ℤ} (hA1 : 2 ^ 23 ≤ A) (hA2 : A < 2 ^ 24) (hB1 : 2 ^ 23 ≤ B)
    (hB2 : B < 2 ^ 24) (h : (A : ℝ) * 2 ^ a = B * 2 ^ b) : a = b ∧ A = B := by
  have key : ∀ {A B : ℕ} {a b : ℤ}, A < 2 ^ 24 → 2 ^ 23 ≤ B → a < b →
      (A : ℝ) * 2 ^ a < B * 2 ^ b := by
    intro A B a b hA hB hab
    have hA' : (A : ℝ) < 2 ^ 24 := by exact_mod_cast hA
    have hB' : (2 : ℝ) ^ 23 ≤ B := by exact_mod_cast hB
    have hp : (0 : ℝ) < 2 ^ a := zpow_pos (by norm_num) _
    have hq : (2 : ℝ) ^ (a + 1) ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add_one₀ (by norm_num)] at hq
    calc (A : ℝ) * 2 ^ a < 2 ^ 24 * 2 ^ a := mul_lt_mul_of_pos_right hA' hp
      _ = 2 ^ 23 * (2 ^ a * 2) := by ring
      _ ≤ B * 2 ^ b := mul_le_mul hB' hq (by positivity) (by positivity)
  have hab : a = b := by
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h (key hA2 hB1 h').ne
    · exact h'
    · exact absurd h (key hB2 hA1 h').ne'
  subst hab
  refine ⟨rfl, ?_⟩
  have := mul_right_cancel₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) a).ne' h
  exact_mod_cast this

/-- The word of a positive binary32 `N·2^(K-23)`, normal. -/
theorem word_of_val (x : Binary32) (hx : Fin32 x) {N E dd : ℕ}
    (hv : val x = N * 2 ^ ((E : ℤ) - 151 + dd - 23)) (hK : -126 ≤ (E : ℤ) - 151 + dd)
    (hN1 : 2 ^ 23 ≤ N) (hN2 : N < 2 ^ 24) :
    ExecFloat.Binary.toNatBits x = (E + dd - 24) * 2 ^ 23 + (N - 2 ^ 23) := by
  have hw := bits32_lt x
  have hp : (0 : ℝ) < 2 ^ ((E : ℤ) - 151 + dd - 23) := zpow_pos (by norm_num) _
  have hN : (2 : ℝ) ^ 23 ≤ N := by exact_mod_cast hN1
  have hpos : (2 : ℝ) ^ ((E : ℤ) - 151 + dd) ≤ val x := by
    have e : (2 : ℝ) ^ ((E : ℤ) - 151 + dd) = 2 ^ 23 * 2 ^ ((E : ℤ) - 151 + dd - 23) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [hv, e]; exact mul_le_mul_of_nonneg_right hN hp.le
  have hpos0 : 0 < val x := lt_of_lt_of_le (zpow_pos (by norm_num) _) hpos
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · exfalso
    have h := abs_val_lt_of_word32 (x := x) (by omega)
    have h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ ((E : ℤ) - 151 + dd) :=
      zpow_le_zpow_right₀ (by norm_num) hK
    have h3 := (le_abs_self (val x)).trans_lt h
    linarith only [h2, h3, hpos]
  have hv' := val_of_word x hx hE0
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv' ⊢
  have hS : w / 2 ^ 31 = 0 := by
    by_contra hS
    have hS1 : w / 2 ^ 31 = 1 := by omega
    simp only [hS1, ↓reduceIte] at hv'
    have : (0 : ℝ) ≤ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      positivity
    linarith only [this, hv', hpos0]
  simp only [show ¬w / 2 ^ 31 = 1 by omega, ↓reduceIte, one_mul] at hv'
  rw [hv] at hv'
  obtain ⟨h1, h2⟩ := mant_eq hN1 hN2 (by omega) (by omega) hv'
  omega

/-- The word of a positive binary32 `N·2^ulpE(K)`, the point of `nearS`: `nearWord`. -/
theorem word_of_near (x : Binary32) (hx : Fin32 x) (hpos : 0 < val x) {N E dd : ℕ}
    (hv : val x = N * 2 ^ ulpE ((E : ℤ) - 151 + dd)) (hN2 : N < 2 ^ 24)
    (hN1 : E + dd < 25 ∨ 2 ^ 23 ≤ N) :
    ExecFloat.Binary.toNatBits x = Mathri.LaneGeo.nearWord E dd N := by
  unfold Mathri.LaneGeo.nearWord
  by_cases h25 : 25 ≤ E + dd
  · simp only [h25, ↓reduceIte]
    have hU : ulpE ((E : ℤ) - 151 + dd) = (E : ℤ) - 151 + dd - 23 := by unfold ulpE; omega
    rw [hU] at hv
    exact word_of_val x hx hv (by omega) (by omega) hN2
  simp only [h25, ↓reduceIte]
  have hU : ulpE ((E : ℤ) - 151 + dd) = -149 := by unfold ulpE; omega
  rw [hU] at hv
  have hw := bits32_lt x
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · have hv' := val_of_word_sub x hE0
    generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv' ⊢
    have hS : w / 2 ^ 31 = 0 := by
      by_contra hS
      have hS1 : w / 2 ^ 31 = 1 := by omega
      simp only [hS1, ↓reduceIte] at hv'
      have : (0 : ℝ) ≤ ((w % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (-149 : ℤ) := by positivity
      linarith only [this, hv', hpos]
    simp only [show ¬w / 2 ^ 31 = 1 by omega, ↓reduceIte, one_mul] at hv'
    rw [hv] at hv'
    have : (N : ℝ) = ((w % 2 ^ 23 : ℕ) : ℝ) := mul_right_cancel₀ hp.ne' hv'
    have : N = w % 2 ^ 23 := by exact_mod_cast this
    omega
  · have hv' := val_of_word x hx hE0
    generalize ExecFloat.Binary.toNatBits x = w at hw hE0 hv' ⊢
    have hS : w / 2 ^ 31 = 0 := by
      by_contra hS
      have hS1 : w / 2 ^ 31 = 1 := by omega
      simp only [hS1, ↓reduceIte] at hv'
      have : (0 : ℝ) ≤ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) *
          2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by positivity
      linarith only [this, hv', hpos]
    simp only [show ¬w / 2 ^ 31 = 1 by omega, ↓reduceIte, one_mul] at hv'
    rw [hv] at hv'
    have hN1' : 2 ^ 23 ≤ N := by
      have e1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have e2 : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right _ _
      have : (2 : ℝ) ^ 23 * 2 ^ (-149 : ℤ) ≤ N * 2 ^ (-149 : ℤ) := by
        rw [hv']; exact mul_le_mul e2 e1 hp.le (by positivity)
      have : (2 : ℝ) ^ 23 ≤ N := le_of_mul_le_mul_right this hp
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := mant_eq hN1' hN2 (by omega) (by omega) hv'
    omega

/-- A finite binary32 is below `2^128`. -/
theorem val_lt_128 (x : Binary32) (hx : Fin32 x) : val x < 2 ^ 128 := by
  have hw := bits32_lt x
  by_cases hE0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · have h := (le_abs_self (val x)).trans_lt (abs_val_lt_of_word32 (x := x) (by omega))
    have : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith only [h, this]
  have h255 := expField_ne_255 x hx
  rw [val_of_word x hx hE0]
  generalize ExecFloat.Binary.toNatBits x = w at hw hE0 h255 ⊢
  have hA : ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) < 2 ^ 24 := by
    have : 2 ^ 23 + w % 2 ^ 23 < 2 ^ 24 := by omega
    exact_mod_cast this
  have hq : (2 : ℝ) ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ 2 ^ (104 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hp : (0 : ℝ) < 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := zpow_pos (by norm_num) _
  have hAq : ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) < 2 ^ 128 := by
    calc _ < (2 : ℝ) ^ 24 * 2 ^ (104 : ℤ) := mul_lt_mul hA hq hp (by norm_num)
      _ = 2 ^ 128 := by norm_num
  split_ifs
  · have : (0 : ℝ) ≤ ((2 ^ 23 + w % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      positivity
    linarith only [this, hAq]
  · linarith only [hAq]

end Mathri.Log.F32.CR
