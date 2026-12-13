/-
The output of the accurate path of the correctly rounded `powf`: the binary32 word of `RN(v)` from
`N ≈ v·2^(128 - ie)`, `2^128 ≤ N < 2^129`, and `ie' = ie + 2048`, when
`|v - N·2^(ie-128)| ≤ 2^23·2^(ie-128)`.

The rounding position is bit `s = 105 + a` of `N`, with `a = -126 - ie` below the normal range
(capped at 26, where everything rounds to `0`). With `h = 2^(s-1)` and the window `w = 2^24`,

    P₁ = ⌊(N + w + h)/2^s⌋,  P₀ = ⌊(N - w + h)/2^s⌋

are `N` rounded half up from both ends of the window (`pfR`, from `⌊(N ± w)/2^96⌋`, as the word
program computes them). When they agree, `v` is nearer to `P₁·2^K` than half of `2^K = 2^s·2^(ie-128)`
(`pf_near`). When they differ, a midpoint lies within the window: `PowFar` makes `v` that midpoint,
which rounds to the even of `P₀` and `P₁ = P₀ + 1` (`pf_mid`, `pf_tie`). The word adds
`max(0, ie + 126)·2^23`, and stops at `+∞` (`pfOut_spec`).
-/
module

public import Mathri.Pow.F32.CR.Round
public import Mathri.F32.RoundNear

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-! ## The model -/

/-- The shift below the normal range: `-126 - ie`, capped at 26. -/
def pfA (ie' : ℕ) : ℕ := if 1922 ≤ ie' then 0 else min (1922 - ie') 26

/-- The exponent field less one: `ie + 126` in the normal range, `0` below. -/
def pfE (ie' : ℕ) : ℕ := if 1922 ≤ ie' then ie' - 1922 else 0

/-- `⌊(X + 2^(s-1))/2^s⌋`, from `⌊X/2^96⌋`. -/
def pfR (X s : ℕ) : ℕ := (X / 2 ^ 96 + 2 ^ (s - 97)) / 2 ^ (s - 96)

/-- The significand: `N` rounded at bit `s`, a midpoint within `2^24` taken as exact. -/
def pfP (N s : ℕ) : ℕ :=
  if pfR (N + 2 ^ 24) s = pfR (N - 2 ^ 24) s then pfR (N + 2 ^ 24) s
  else pfR (N + 2 ^ 24) s - pfR (N + 2 ^ 24) s % 2

/-- **The output word.** -/
def pfOut (N ie' : ℕ) : ℕ := min (pfP N (105 + pfA ie') + pfE ie' * 2 ^ 23) 0x7f800000

theorem pfR_eq (X : ℕ) {s : ℕ} (hs : 97 ≤ s) : pfR X s = (X + 2 ^ (s - 1)) / 2 ^ s := by
  unfold pfR
  have e1 : 2 ^ (s - 1) = 2 ^ (s - 97) * 2 ^ 96 := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ s = 2 ^ 96 * 2 ^ (s - 96) := by rw [← pow_add]; congr 1; omega
  rw [e1, ← Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ 96), e2, Nat.div_div_eq_div_mul]

/-! ## The significand -/

/-- Bounds on `⌊(N ± 2^24 + 2^(s-1))/2^s⌋`: at most `2^24` from `s ≥ 105`, `0` at `s ≥ 131`, at
least `2^23` at `s = 105`. -/
theorem pf_P_le {N s : ℕ} (hN2 : N < 2 ^ 129) (hs : 105 ≤ s) (c : ℕ) (hc : c ≤ 2 ^ 24) :
    (N + c + 2 ^ (s - 1)) / 2 ^ s ≤ 2 ^ 24 := by
  have hS : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have hH : 2 ^ 104 ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h129 : 2 ^ 129 ≤ 2 ^ 24 * 2 ^ s := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
  omega

theorem pf_P_zero {N s : ℕ} (hN2 : N < 2 ^ 129) (hs : 131 ≤ s) (c : ℕ) (hc : c ≤ 2 ^ 24) :
    (N + c + 2 ^ (s - 1)) / 2 ^ s = 0 := by
  have hS : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have hH : 2 ^ 130 ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Nat.div_eq_of_lt (by omega)

theorem pf_P_ge {N : ℕ} (hN1 : 2 ^ 128 ≤ N) : 2 ^ 23 ≤ (N - 2 ^ 24 + 2 ^ 104) / 2 ^ 105 := by
  rw [Nat.le_div_iff_mul_le (by positivity)]; omega

/-- Just above `2^128`, `N` rounds to `2^23` at bit 105. -/
private theorem pf_P_23 {N : ℕ} (hN1 : 2 ^ 128 ≤ N) (hN2 : N < 2 ^ 128 + 2 ^ 23) :
    (N + 2 ^ 24 + 2 ^ (105 - 1)) / 2 ^ 105 = 2 ^ 23 := by
  generalize hM : N + 2 ^ 24 + 2 ^ (105 - 1) = M
  have h1 : 2 ^ 23 * 2 ^ 105 ≤ M := by
    have : (2 : ℕ) ^ 23 * 2 ^ 105 = 2 ^ 128 := by norm_num
    rw [this]; omega
  have h2 : M < (2 ^ 23 + 1) * 2 ^ 105 := by
    have : ((2 : ℕ) ^ 23 + 1) * 2 ^ 105 = 2 ^ 128 + 2 ^ 105 := by norm_num
    have : (2 : ℕ) ^ (105 - 1) = 2 ^ 104 := rfl
    omega
  exact Nat.div_eq_of_lt_le h1 h2

private theorem pf_even (p : ℕ) : (if p % 2 = 1 then p + 1 else p) = p + 1 - (p + 1) % 2 := by
  split_ifs <;> omega

/-! ## The regimes of `ie'` -/

theorem pfA_cases (ie' : ℕ) :
    (1922 ≤ ie' ∧ pfA ie' = 0 ∧ pfE ie' = ie' - 1922) ∨
      (ie' < 1922 ∧ 0 < pfA ie' ∧ pfA ie' ≤ 26 ∧ pfE ie' = 0 ∧
        (ie' : ℤ) - 2071 + pfA ie' ≤ -149 ∧ (pfA ie' ≤ 25 → (ie' : ℤ) - 2071 + pfA ie' = -149)) := by
  unfold pfA pfE
  by_cases h : 1922 ≤ ie'
  · left; simp [h]
  · right
    simp only [h, ite_false]
    have h1 := Nat.min_le_left (1922 - ie') 26
    have h2 := Nat.min_le_right (1922 - ie') 26
    have h3 : min (1922 - ie') 26 = 1922 - ie' ∨ min (1922 - ie') 26 = 26 := by omega
    refine ⟨by omega, by omega, h2, trivial, ?_, fun h4 => ?_⟩ <;> omega

/-- The grid point `P·2^K`, `P ≤ 2^24`, `K ≥ -149`, or `P = 0`. -/
private theorem pf_onGrid {P : ℕ} {K : ℤ} (hP : P ≤ 2 ^ 24) (hK : -149 ≤ K ∨ P = 0) :
    OnGrid ((P : ℤ) * (2 : ℝ) ^ K) := by
  rcases hK with hK | hK
  · rcases Nat.lt_or_ge P (2 ^ 24) with h | h
    · exact ⟨P, K, rfl, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h, hK⟩
    · have hP' : P = 2 ^ 24 := by omega
      refine ⟨2 ^ 23, K + 1, ?_, by norm_num, by omega⟩
      rw [hP', zpow_add_one₀ (by norm_num)]; push_cast; ring
  · subst hK; exact ⟨0, -149, by simp, by norm_num, le_refl _⟩

set_option maxHeartbeats 400000 in
/-- **The significand rounds `v`**, for `v ≤ 2^128` with `PowFar` from `2^-151` up. -/
theorem pf_round {v : ℝ} {N ie' : ℕ} (hN1 : 2 ^ 128 ≤ N) (hN2 : N < 2 ^ 129)
    (hv : |v - N * (2 : ℝ) ^ ((ie' : ℤ) - 2176)| ≤ 2 ^ 23 * (2 : ℝ) ^ ((ie' : ℤ) - 2176))
    (hfar : 1 / 2 ^ 151 ≤ v → PowFar v) :
    Model.roundAt fmt v = pfP N (105 + pfA ie') * (2 : ℝ) ^ ((ie' : ℤ) - 2071 + pfA ie') := by
  set a := pfA ie' with ha
  set s := 105 + a with hsd
  set u := (2 : ℝ) ^ ((ie' : ℤ) - 2176) with hud
  set K := (ie' : ℤ) - 2071 + a with hKd
  have hu : 0 < u := zpow_pos (by norm_num) _
  have hK : (2 : ℝ) ^ K = 2 ^ s * u := by
    rw [hud, hKd, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; rw [hsd]; push_cast; ring
  have hs : 105 ≤ s := by omega
  have hreg := pfA_cases ie'
  rw [← ha] at hreg
  unfold pfP
  rw [pfR_eq _ (by omega), pfR_eq _ (by omega)]
  set P1 := (N + 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s with hP1
  set P0 := (N - 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s with hP0
  have hP1le : P1 ≤ 2 ^ 24 := pf_P_le hN2 hs _ (le_refl _)
  have hP0le : P0 ≤ 2 ^ 24 := by
    have := pf_P_le hN2 hs (N := N) 0 (by norm_num)
    exact le_trans (Nat.div_le_div_right (by omega)) this
  have hv' := abs_le.1 hv
  have hKs : (2 : ℝ) ^ K / 2 = 2 ^ s * u / 2 := by rw [hK]
  -- the multiples of `2^K`
  have hmul : ∀ z : ℝ, (K ≤ -149 ∨ ((2 : ℝ) ^ (K + 23) ≤ z ∧ z < 2 ^ (K + 25))) →
      ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
    intro z hz
    rcases hz with hz | ⟨hz1, hz2⟩
    · exact roundAt_mul_of_le z hz
    · rcases hreg with ⟨-, ha0, -⟩ | ⟨-, -, -, -, hK1, -⟩
      · rcases le_or_gt K (-149) with hK1 | hK1
        · exact roundAt_mul_of_le z hK1
        · exact roundAt_mul_of_binade (by omega) hz1 hz2
      · exact roundAt_mul_of_le z hK1
  have hNr1 : (2 : ℝ) ^ 128 ≤ N := by exact_mod_cast hN1
  have hNr2 : (N : ℝ) < 2 ^ 129 := by exact_mod_cast hN2
  have hNu1 : 2 ^ 128 * u ≤ N * u := mul_le_mul_of_nonneg_right hNr1 hu.le
  have hNu2 : N * u ≤ 2 ^ 129 * u := mul_le_mul_of_nonneg_right hNr2.le hu.le
  have hK0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  -- the regime at `s = 105`: `2^K = 2^105·u`
  have hK105 : s = 105 → (2 : ℝ) ^ K = 2 ^ 105 * u := fun h => by rw [hK, h]
  have hzp : ∀ j : ℤ, (2 : ℝ) ^ (K + j) = 2 ^ K * 2 ^ j := fun j => zpow_add₀ (by norm_num) K j
  by_cases heq : P1 = P0
  · rw [ite_eq_left heq]
    have f1 : P1 * 2 ^ s ≤ N - 2 ^ 24 + 2 ^ (s - 1) := by rw [heq]; exact Nat.div_mul_le_self _ _
    have f2 : N + 2 ^ 24 + 2 ^ (s - 1) < (P1 + 1) * 2 ^ s := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
    have hn := pf_near hu (by omega) (by omega) f1 f2 hv
    rw [← hK] at hn
    have hg : OnGrid ((P1 : ℤ) * (2 : ℝ) ^ K) := by
      refine pf_onGrid hP1le ?_
      rcases hreg with ⟨hie, ha0, -⟩ | ⟨-, -, ha26, -, -, hK2⟩
      · left; omega
      · rcases Nat.lt_or_ge a 26 with h | h
        · left; have := hK2 (by omega); omega
        · right; exact pf_P_zero hN2 (by omega) _ (le_refl _)
    by_cases hlow : -148 ≤ K ∧ v < 2 ^ (K + 23)
    · -- just below `2^ie`: `P₁ = 2^23`, and `v` rounds to `2^(K+23)`
      obtain ⟨hK1, hv1⟩ := hlow
      have hs105 : s = 105 := by
        rcases hreg with ⟨hie, ha0, -⟩ | ⟨-, -, -, -, hK2, -⟩
        · omega
        · omega
      have hK' := hK105 hs105
      have e23 : (2 : ℝ) ^ (K + 23) = 2 ^ 128 * u := by rw [hzp, hK']; ring
      rw [e23] at hv1
      have hNlt : (N : ℝ) < 2 ^ 128 + 2 ^ 23 := by
        have : (N : ℝ) * u < (2 ^ 128 + 2 ^ 23) * u := by linarith only [hv'.1, hv1]
        exact lt_of_mul_lt_mul_right this hu.le
      have hNlt' : N < 2 ^ 128 + 2 ^ 23 := by exact_mod_cast hNlt
      have hP23 : P1 = 2 ^ 23 := by
        have e1 : P1 = (N + 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s := rfl
        rw [e1, hs105]
        exact pf_P_23 hN1 hNlt'
      rw [hP23]
      have eT : ((2 ^ 23 : ℕ) : ℝ) * 2 ^ K = 2 ^ (K + 23) := by rw [hzp]; push_cast; ring
      rw [eT]
      have hm' : ∃ m : ℤ, Model.roundAt fmt v = m * 2 ^ (K - 1) := by
        rcases le_or_gt (K - 1) (-149) with h | h
        · exact roundAt_mul_of_le v h
        · refine roundAt_mul_of_binade (by omega) ?_ ?_
          · rw [show K - 1 + 23 = K + 22 by ring, hzp, hK']
            have : (2 : ℝ) ^ (22 : ℤ) = 2 ^ 22 := by norm_num
            rw [this]; nlinarith only [hv'.1, hNu1, hu]
          · rw [show K - 1 + 25 = K + 24 by ring, hzp, hK']
            have : (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 := by norm_num
            rw [this]; nlinarith only [hv1, hu]
      refine roundAt_eq_pow (by omega) (by omega) hm' ?_
      rw [e23, abs_lt]
      have : (2 : ℝ) ^ (K - 1) / 2 = 2 ^ 103 * u := by
        rw [zpow_sub₀ (by norm_num), hK']; norm_num; ring
      rw [this]
      constructor <;> nlinarith only [hv'.1, hv1, hNu1, hu]
    · have hm := hmul v (by
        by_cases hK1 : K ≤ -149
        · exact Or.inl hK1
        · right
          have hs105 : s = 105 := by
            rcases hreg with ⟨-, ha0, -⟩ | ⟨-, -, -, -, hK2, -⟩
            · omega
            · omega
          have hK' := hK105 hs105
          refine ⟨by by_contra h; exact hlow ⟨by omega, lt_of_not_ge h⟩, ?_⟩
          rw [hzp, hK']
          have : (2 : ℝ) ^ (25 : ℤ) = 2 ^ 25 := by norm_num
          rw [this]; nlinarith only [hv'.2, hNu2, hu])
      have e := roundAt_eq_of_near hm hg (by push_cast; exact hn)
      push_cast at e; exact e
  · rw [ite_eq_right heq]
    obtain ⟨hP, hm⟩ := pf_win (by omega) (by omega) heq
    rw [← hP0] at hm
    -- a window needs `s ≤ 130`: `-149 ≤ K`, and `P₀ ≥ 2^23` at `s = 105`
    have hs130 : s ≤ 130 := by
      by_contra h
      have z1 : P1 = 0 := pf_P_zero hN2 (by omega) _ (le_refl _)
      have z0 : P0 = 0 := Nat.eq_zero_of_le_zero (le_trans (Nat.div_le_div_right (by omega))
        (pf_P_zero hN2 (N := N) (s := s) (by omega) 0 (by norm_num)).le)
      exact heq (by rw [z1, z0])
    have hKlo : -149 ≤ K ∧ (2 ^ 23 ≤ P0 ∨ K = -149) ∧ (K ≤ -149 ∨ s = 105) := by
      rcases hreg with ⟨hie, ha0, -⟩ | ⟨-, -, -, -, hK1, hK2⟩
      · have hs105 : s = 105 := by omega
        refine ⟨by omega, Or.inl ?_, Or.inr hs105⟩
        have e1 : P0 = (N - 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s := rfl
        rw [e1, hs105]; exact pf_P_ge hN1
      · have := hK2 (by omega)
        exact ⟨by omega, Or.inr this, Or.inl hK1⟩
    obtain ⟨hK1, hn, hreg'⟩ := hKlo
    have hP0lt : P0 < 2 ^ 24 := by omega
    have hP0g : OnGrid ((P0 : ℤ) * (2 : ℝ) ^ K) := pf_onGrid (by omega) (Or.inl hK1)
    have hP1g : OnGrid (((P0 + 1 : ℕ) : ℤ) * (2 : ℝ) ^ K) := pf_onGrid (by omega) (Or.inl hK1)
    -- the multiples of `2^K` around the two neighbours
    have hbin : ∀ z : ℝ, (2 ^ 23 : ℝ) * 2 ^ K ≤ z → z < 2 ^ 25 * 2 ^ K →
        ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
      intro z hz1 hz2
      rcases hreg' with h | h
      · exact hmul z (Or.inl h)
      · refine hmul z (Or.inr ⟨?_, ?_⟩)
        · rw [hzp]; norm_num; linarith only [hz1]
        · rw [hzp]; norm_num; linarith only [hz2]
    have hP0r : (P0 : ℝ) < 2 ^ 24 := by exact_mod_cast hP0lt
    have hr0 : ∀ z, (P0 : ℝ) * 2 ^ K ≤ z → z < P0 * 2 ^ K + 2 ^ K / 2 →
        Model.roundAt fmt z = P0 * 2 ^ K := by
      intro z h1 h2
      have hmz : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
        rcases hreg' with h | h
        · exact hmul z (Or.inl h)
        · rcases hn with hn | hn
          · have hn' : (2 : ℝ) ^ 23 ≤ P0 := by exact_mod_cast hn
            refine hbin z ?_ ?_
            · nlinarith only [h1, hn', hK0]
            · nlinarith only [h2, hP0r, hK0]
          · exact hmul z (Or.inl (by omega))
      have e := roundAt_eq_of_near hmz hP0g (by
        push_cast; rw [abs_lt]; constructor <;> linarith only [h1, h2, hK0])
      push_cast at e; exact e
    have hr1 : ∀ z, ((P0 : ℝ) + 1) * 2 ^ K - 2 ^ K / 2 < z → z ≤ ((P0 : ℝ) + 1) * 2 ^ K →
        Model.roundAt fmt z = ((P0 : ℝ) + 1) * 2 ^ K := by
      intro z h1 h2
      have hmz : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K := by
        rcases hreg' with h | h
        · exact hmul z (Or.inl h)
        · rcases hn with hn | hn
          · have hn' : (2 : ℝ) ^ 23 ≤ P0 := by exact_mod_cast hn
            refine hbin z ?_ ?_
            · nlinarith only [h1, hn', hK0]
            · nlinarith only [h2, hP0r, hK0]
          · exact hmul z (Or.inl (by omega))
      have e := roundAt_eq_of_near hmz hP1g (by
        push_cast; rw [abs_lt]; constructor <;> linarith only [h1, h2, hK0])
      push_cast at e; exact e
    -- `v ≥ 2^(K-2) ≥ 2^-151`, for `PowFar`
    have hv151 : 1 / 2 ^ 151 ≤ v := by
      have hm' := abs_le.1 hm
      have hS : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
      have hs1 : (2 : ℝ) ^ 104 ≤ 2 ^ (s - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hP0n : (0 : ℝ) ≤ P0 := by positivity
      have hNlo : 2 ^ (s - 1) - 2 ^ 24 ≤ (N : ℝ) := by nlinarith only [hm'.1, hP0n, hs1]
      have h1 := mul_le_mul_of_nonneg_right hNlo hu.le
      have hq : (2 : ℝ) ^ K / 4 ≤ v := by
        rw [hK, hS]; nlinarith only [h1, hv'.1, hs1, hu]
      have hK149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) hK1
      have : (1 : ℝ) / 2 ^ 151 = 2 ^ (-149 : ℤ) / 4 := by norm_num
      rw [this]
      exact le_trans (div_le_div_of_nonneg_right hK149 (by norm_num)) hq
    have hvm := pf_mid hu hK hs hN1 hN2 hm hv (hfar hv151) hr0 hr1
    have hP' : P1 = P0 + 1 := hP
    rw [hvm, pf_tie hP0lt hK1 hn, hP']
    rw [pf_even P0]

end Mathri.Pow
