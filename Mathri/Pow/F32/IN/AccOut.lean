/-
The output of the accurate path of `powf_in`: the ends of `v` from `N ≈ v·2^(128 - ie)`,
`2^128 ≤ N < 2^129`, `ie' = ie + 2048`, when `|v - N·2^(ie-128)| ≤ 2^23·2^(ie-128)`, as the word of
`Mathri.Pow.InN`.

With the rounding position `s = 105 + a` of `Mathri.Pow.pfOut`, `N` is truncated from both ends of
the window `2^24`:

    T₁ = ⌊(N + 2^24)/2^s⌋,  T₀ = ⌊(N - 2^24)/2^s⌋

When they agree, `v` lies strictly between `T·2^K` and `(T + 1)·2^K`, `2^K = 2^s·2^(ie-128)`: the ends
`[w, w + 1]`, `w = T + max(0, ie + 126)·2^23`. When they differ, `T₁·2^K` lies within `3·2^23` units
of `v`, so `v` is that binary32 (`PowNear`): the word `w + 2^31`, the ends `[w, w]`
(`pfOutIn_spec`).
-/
module

public import Mathri.Pow.F32.IN.Ends
public import Mathri.Pow.F32.CR.AccWord
import Mathri.F32.EndsX

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-- **The output word** of the accurate path of `powf_in`. -/
def pfOutIn (N ie' : ℕ) : ℕ :=
  (N + 2 ^ 24) / 2 ^ (105 + pfA ie') + pfE ie' * 2 ^ 23 +
    if (N + 2 ^ 24) / 2 ^ (105 + pfA ie') = (N - 2 ^ 24) / 2 ^ (105 + pfA ie') then 0 else 2 ^ 31

/-- The truncations: `T·2^s ≤ X < (T + 1)·2^s`, as reals in units of `u`. -/
private theorem trunc_bounds (X s : ℕ) {u : ℝ} (hu : 0 < u) :
    (((X / 2 ^ s : ℕ) : ℝ) * 2 ^ s * u ≤ X * u) ∧ ((X : ℝ) * u < ((X / 2 ^ s : ℕ) + 1) * 2 ^ s * u) := by
  have a := Nat.div_mul_le_self X (2 ^ s)
  have b : X < (X / 2 ^ s + 1) * 2 ^ s := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have a' : ((X / 2 ^ s : ℕ) : ℝ) * 2 ^ s ≤ X := by exact_mod_cast a
  have b' : (X : ℝ) < ((X / 2 ^ s : ℕ) + 1) * 2 ^ s := by exact_mod_cast b
  exact ⟨mul_le_mul_of_nonneg_right a' hu.le, mul_lt_mul_of_pos_right b' hu⟩

/-- Normal words below `+∞` have values below `2^128`: `P + E·2^23 ≥ 0x7f800000` puts `P·2^(E-149)`
at `2^128` or above. -/
private theorem word_top {P E : ℕ} (h1 : 2 ^ 23 ≤ P) (h2 : P ≤ 2 ^ 24)
    (h : (P : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 149) < 2 ^ 128) : P + E * 2 ^ 23 < 0x7f800000 := by
  by_contra hc
  have hE : 254 ≤ E ∨ (E = 253 ∧ P = 2 ^ 24) := by omega
  have hP : (2 : ℝ) ^ 23 ≤ P := by exact_mod_cast h1
  rcases hE with hE | ⟨hE, hP'⟩
  · have : (2 : ℝ) ^ (105 : ℤ) ≤ 2 ^ ((E : ℤ) - 149) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 := mul_le_mul hP this (by positivity) (by positivity)
    norm_num at h3
    linarith
  · subst hE hP'
    norm_num at h

set_option maxHeartbeats 1000000 in
/-- **The output of `powf_in`'s accurate path encloses `v`**, for `0 < v < 2^128 - 2^102` within
`2^23` units of `N·2^(ie-128)`, with `PowNear` from `2^-151` up. -/
theorem pfOutIn_spec {v : ℝ} {N ie' : ℕ} (hN1 : 2 ^ 128 ≤ N) (hN2 : N < 2 ^ 129)
    (hv : |v - N * (2 : ℝ) ^ ((ie' : ℤ) - 2176)| ≤ 2 ^ 23 * (2 : ℝ) ^ ((ie' : ℤ) - 2176))
    (hv0 : 0 < v) (hvM : v < 2 ^ 128 - 2 ^ 102) (hnear : 1 / 2 ^ 151 ≤ v → PowNear v) :
    InN (pfOutIn N ie') v := by
  set a := pfA ie' with ha
  set s := 105 + a with hsd
  set u := (2 : ℝ) ^ ((ie' : ℤ) - 2176) with hud
  set K := (ie' : ℤ) - 2071 + a with hKd
  have hu : 0 < u := zpow_pos (by norm_num) _
  have hK : (2 : ℝ) ^ K = 2 ^ s * u := by
    rw [hud, hKd, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; rw [hsd]; push_cast; ring
  have hK0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hs105 : (2 : ℝ) ^ 105 ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
  have hreg := pfA_cases ie'
  rw [← ha] at hreg
  have hv' := abs_le.1 hv
  set T1 := (N + 2 ^ 24) / 2 ^ s with hT1
  set T0 := (N - 2 ^ 24) / 2 ^ s with hT0
  obtain ⟨f1, f2⟩ := trunc_bounds (N + 2 ^ 24) s hu
  obtain ⟨g1, g2⟩ := trunc_bounds (N - 2 ^ 24) s hu
  rw [← hT1] at f1 f2
  rw [← hT0] at g1 g2
  have hNs : ((N - 2 ^ 24 : ℕ) : ℝ) = N - 2 ^ 24 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  push_cast at f1 f2
  rw [hNs] at g1 g2
  -- bounds on the truncations
  have hT1le : T1 ≤ 2 ^ 24 := by
    rw [hT1, Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have : 2 ^ 105 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 129 ≤ 2 ^ 24 * 2 ^ s := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hT01 : T0 ≤ T1 := Nat.div_le_div_right (by omega)
  have hNu1 : (2 : ℝ) ^ 128 * u ≤ N * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hN1) hu.le
  -- the regimes
  have hnorm : a = 0 → 2 ^ 23 ≤ T1 ∧ 2 ^ 23 - 1 ≤ T0 ∧ T0 < 2 ^ 24 := by
    intro h0
    have e : s = 105 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hT1, e, Nat.le_div_iff_mul_le (by positivity)]; omega
    · rw [hT0, e, Nat.le_div_iff_mul_le (by positivity)]; omega
    · rw [hT0, e, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hsub : 0 < a → T0 < 2 ^ 23 := by
    intro h0
    rw [hT0, Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ 106 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 129 ≤ 2 ^ 23 * 2 ^ s := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h26 : 26 ≤ a → T1 = 0 := by
    intro h
    rw [hT1]; apply Nat.div_eq_of_lt
    have : 2 ^ 131 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  unfold pfOutIn
  rw [← ha, ← hsd, ← hT1, ← hT0]
  clear_value T1 T0
  by_cases heq : T1 = T0
  · -- `v` strictly between `T·2^K` and `(T + 1)·2^K`
    rw [ite_eq_left heq, add_zero]
    have lo : (T1 : ℝ) * 2 ^ K < v := by
      rw [hK, heq]; nlinarith only [g1, hv'.1, hu]
    have hi : v < ((T1 : ℝ) + 1) * 2 ^ K := by
      rw [hK]; nlinarith only [f2, hv'.2, hu]
    rcases hreg with ⟨hie1, ha0, hE⟩ | ⟨hie1, ha0, ha26, hE, hK1, hK2⟩
    · obtain ⟨n1, -, n3⟩ := hnorm ha0
      have hKE : K = ((pfE ie' : ℕ) : ℤ) - 149 := by
        rw [hKd, hE, ha0]; push_cast [show 1922 ≤ ie' from hie1]; ring
      have hT24 : T1 < 2 ^ 24 := by omega
      have hw : T1 + pfE ie' * 2 ^ 23 < 0x7f800000 := by
        refine word_top n1 hT24.le ?_
        rw [← hKE]; linarith
      obtain ⟨fl, vl⟩ := pf_word_normal n1 hT24.le hw
      refine ⟨_, _, by omega, .inl ⟨rfl, .inl rfl⟩, enclX_step hw (by rw [vl, ← hKE]; exact lo) ?_⟩
      by_cases htop : T1 + pfE ie' * 2 ^ 23 + 1 = 0x7f800000
      · exact .inl htop
      · right
        have hw' : (T1 + 1) + pfE ie' * 2 ^ 23 < 0x7f800000 := by omega
        obtain ⟨-, vh⟩ := pf_word_normal (P := T1 + 1) (by omega) (by omega) hw'
        rw [show T1 + pfE ie' * 2 ^ 23 + 1 = (T1 + 1) + pfE ie' * 2 ^ 23 by ring, vh, ← hKE]
        push_cast; exact hi
    · rw [hE, zero_mul, add_zero]
      have hTs : T1 < 2 ^ 23 := by rw [heq]; exact hsub ha0
      have hKle : (2 : ℝ) ^ K ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hK1
      obtain ⟨fl, vl⟩ := pf_word_sub (P := T1) hTs.le
      obtain ⟨-, vh⟩ := pf_word_sub (P := T1 + 1) (by omega)
      refine ⟨_, _, by omega, .inl ⟨rfl, .inl rfl⟩, enclX_step (by omega) ?_ (.inr ?_)⟩
      · rw [vl]
        rcases Nat.eq_zero_or_pos T1 with h0 | h0
        · rw [h0]; simpa using hv0
        · have : (ie' : ℤ) - 2071 + a = -149 := hK2 (by
            by_contra h; exact absurd (h26 (by omega)) (by omega))
          rw [show (-149 : ℤ) = K by rw [hKd, this]]; exact lo
      · rw [vh]; push_cast
        have := mul_le_mul_of_nonneg_left hKle (by positivity : (0 : ℝ) ≤ (T1 : ℝ) + 1)
        linarith
  · -- a binary32 within the window: `v` is that binary32
    rw [ite_eq_right heq]
    have hT1p : T0 + 1 = T1 := by
      have hlt : T0 < T1 := lt_of_le_of_ne hT01 (Ne.symm heq)
      by_contra hc
      have : T0 + 2 ≤ T1 := by omega
      have h2 : (T0 + 2 : ℝ) ≤ T1 := by exact_mod_cast this
      have hs26 : (2 : ℝ) ^ 26 ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
      have hsu : 0 < (2 : ℝ) ^ s * u := by positivity
      nlinarith only [h2, g2, f1, hsu, hs26, hu]
    have ha26 : a < 26 := by
      by_contra h; exact heq (by have := h26 (by omega); omega)
    have hKlo : -149 ≤ K := by
      rcases hreg with ⟨hie1, ha0, -⟩ | ⟨-, -, -, -, -, hK2⟩
      · rw [hKd, ha0]; push_cast; omega
      · rw [hKd, hK2 (by omega)]
    -- `|v - T₁·2^K| ≤ 3·2^23·u`
    have hP1 : (T1 : ℝ) * 2 ^ K - 2 ^ 24 * u ≤ N * u := by
      rw [hK]; linarith only [f1]
    have hP2 : (N : ℝ) * u - 2 ^ 24 * u < T1 * 2 ^ K := by
      rw [hK, ← hT1p]; push_cast; linarith only [g2]
    have hd : |v - T1 * 2 ^ K| ≤ 3 * 2 ^ 23 * u := by
      rw [abs_le]; constructor <;> linarith only [hv'.1, hv'.2, hP1, hP2]
    have hu2 : u * 2 ^ 105 ≤ 2 ^ K := by
      rw [hK, mul_comm]; exact mul_le_mul_of_nonneg_right hs105 hu.le
    have hdK : 3 * 2 ^ 23 * u < (2 : ℝ) ^ (K - 2) := by
      rw [zpow_sub₀ (by norm_num)]; norm_num
      nlinarith only [hu2, hu]
    have hT1pos : 0 < T1 := by omega
    have hT1r : (1 : ℝ) ≤ T1 := by exact_mod_cast hT1pos
    -- `v ≥ 2^-151`, and no binary32 within `2^-100·v`
    have hvK : (2 : ℝ) ^ K / 2 ≤ v := by
      have := abs_le.1 hd
      have : (2 : ℝ) ^ (K - 2) = 2 ^ K / 4 := by rw [zpow_sub₀ (by norm_num)]; norm_num
      nlinarith only [this, hdK, (abs_le.1 hd).1, hT1r, hK0]
    have h151 : 1 / 2 ^ 151 ≤ v := by
      have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) hKlo
      rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h1
      linarith only [h1, hvK]
    have hvbig : 3 * 2 ^ 23 * u < v / 2 ^ 100 := by
      nlinarith only [hv'.1, hNu1, hu]
    -- the word of `T₁·2^K`
    have hT1M : (T1 : ℝ) * 2 ^ K < 2 ^ 128 := by
      have : (3 : ℝ) * 2 ^ 23 * u ≤ 2 ^ 101 := by
        linarith only [hv'.1, hNu1, hvM, hu]
      linarith only [(abs_le.1 hd).1, hvM, this]
    obtain ⟨L, hLw, hLle, fL, vL⟩ : ∃ L : ℕ, L = T1 + pfE ie' * 2 ^ 23 ∧ L ≤ 0x7f7fffff ∧
        Fin32 (ExecFloat.Binary.ofNatBits L : Binary32) ∧
        val (ExecFloat.Binary.ofNatBits L : Binary32) = T1 * 2 ^ K := by
      rcases hreg with ⟨hie1, ha0, hE⟩ | ⟨hie1, ha0, -, hE, hK1, hK2⟩
      · obtain ⟨n1, -, -⟩ := hnorm ha0
        have hKE : K = ((pfE ie' : ℕ) : ℤ) - 149 := by
          rw [hKd, hE, ha0]; push_cast [show 1922 ≤ ie' from hie1]; ring
        have hw := word_top n1 hT1le (by rw [← hKE]; exact hT1M)
        obtain ⟨fl, vl⟩ := pf_word_normal n1 hT1le hw
        exact ⟨_, rfl, by omega, fl, by rw [vl, hKE]⟩
      · rw [hE, zero_mul, add_zero]
        have hTs : T1 ≤ 2 ^ 23 := by have := hsub ha0; omega
        obtain ⟨fl, vl⟩ := pf_word_sub hTs
        exact ⟨_, rfl, by omega, fl, by rw [vl, hKd, hK2 (by omega)]⟩
    -- `v` is that binary32
    obtain ⟨z, fz, vz⟩ : ∃ z : Binary32, Fin32 z ∧ val z = v := by
      rcases hnear h151 with h | h
      · exact h
      · have := h _ fL
        rw [vL, abs_sub_comm] at this
        linarith only [this, hd, hvbig]
    have hzL : val z = T1 * 2 ^ K := by
      have e := grid_eq (P := T1) fz hKlo (fun hK1 => ?_) (by rw [vz]; push_cast; linarith only [hd, hdK])
      · push_cast at e; exact e
      · -- the normal regime: `T₁ ≥ 2^23`
        have ha0 : a = 0 := by
          rcases hreg with ⟨-, ha0, -⟩ | ⟨-, -, -, -, hK1', -⟩
          · exact ha0
          · omega
        obtain ⟨n1, -, -⟩ := hnorm ha0
        have : (2 : ℝ) ^ 23 ≤ T1 := by exact_mod_cast n1
        have e1 : (2 : ℝ) ^ (K + 22) = 2 ^ K * 2 ^ 22 := by rw [zpow_add₀ (by norm_num)]; norm_num
        have e2 : (2 : ℝ) ^ (K - 2) = 2 ^ K / 4 := by rw [zpow_sub₀ (by norm_num)]; norm_num
        rw [vz, abs_of_pos hv0, e1]
        nlinarith only [this, (abs_le.1 hd).1, hdK, e2, hK0]
    rw [← hLw]
    refine ⟨L, L, hLle, .inr ⟨rfl, rfl⟩, ?_⟩
    have e : v = val (ExecFloat.Binary.ofNatBits L : Binary32) := by rw [vL, ← hzL, vz]
    rw [e]
    exact enclX_self fL

end Mathri.Pow
