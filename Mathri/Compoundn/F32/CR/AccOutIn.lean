/-
The interval output of the accurate path of `compoundnf` (`cmOutIn`), from the same sum
`N = 2^256 + R` as `cmOut`, with `c = 2^(ie' - 2304)`: the word of `Mathri.Pow.InN`.

From `2^128 - 2^103` up (`ie' = 2176`, or `ie' = 2175` with `⌊(N + 2^120)/2^232⌋ ≥ 2^25 - 1`),
`v` is above the largest finite: `[max, +∞]`. Below, as `powf_in`'s output (`Mathri.Pow.pfOutIn`)
with the window of `cmOut`: with `s = 233 + a` (one step of the result) the truncations

    T₁ = ⌊(N + 2^120)/2^s⌋,  T₀ = ⌊(N - 2^120)/2^s⌋

agree when `v` lies strictly between `T·2^K` and `(T + 1)·2^K`: the ends `[w, w + 1]`,
`w = T + max(0, ie + 126)·2^23`. When they differ, `T₁·2^K` lies within `2^121·c ≤ 2^-130·v` of
`v`, which is then that binary32 (`CmNear`, the form of `Mathri.TMD.compoundnf_in_tmd`): the word
`w + 2^31`, the ends `[w, w]` (`cmOutIn_spec`).

`cmOut2` packs both words of the accurate path in one: `cmOut` below bit 32, `cmOutIn` above, so
that `compoundnf_cr` and `compoundnf_in` share its word programs.
-/
module

public import Mathri.Compoundn.F32.CR.AccOut
public import Mathri.Pow.F32.IN.AccOut
import Mathri.Pow.F32.IN.Mag
import Mathri.F32.EndsX

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-- No binary32 but `v` itself lies within `2^-130·v` of `v`. -/
def CmNear (v : ℝ) : Prop := ∀ z : Binary32, Fin32 z → |val z - v| ≤ v / 2 ^ 130 → val z = v

/-- **The interval output word.** -/
def cmOutIn (R ie' : ℕ) : ℕ :=
  if 2175 * 2 ^ 28 + 2 ^ 25 - 1 ≤ (2 ^ 256 + R + 2 ^ 120) / 2 ^ 232 + ie' * 2 ^ 28 then 0x7f800000
  else (2 ^ 256 + R + 2 ^ 120) / 2 ^ (233 + pfA ie') + pfE ie' * 2 ^ 23 +
    if (2 ^ 256 + R + 2 ^ 120) / 2 ^ (233 + pfA ie') = (2 ^ 256 + R - 2 ^ 120) / 2 ^ (233 + pfA ie')
    then 0 else 2 ^ 31

/-- Both output words: `cmOut` below bit 32, `cmOutIn` above. -/
def cmOut2 (R ie' : ℕ) : ℕ := cmOut R ie' + 2 ^ 32 * cmOutIn R ie'

theorem cmOut_lt (R ie' : ℕ) : cmOut R ie' < 2 ^ 32 := by
  have : cmOut R ie' ≤ 0x7f800000 := by unfold cmOut; exact min_le_right _ _
  omega

/-- The low half of `cmOut2` is `cmOut`. -/
theorem cmOut2_lo (R ie' : ℕ) :
    BitVec.ofNat 32 (cmOut2 R ie') = BitVec.ofNat 32 (cmOut R ie') := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, cmOut2, Nat.add_mul_mod_self_left]

/-- The high half of `cmOut2` is `cmOutIn`. -/
theorem cmOut2_hi (R ie' : ℕ) : cmOut2 R ie' / 2 ^ 32 = cmOutIn R ie' := by
  have := cmOut_lt R ie'
  unfold cmOut2
  omega

set_option maxHeartbeats 1000000 in
/-- **The interval output word encloses `v`**, for `v > 0` within `2^120·c` of `N·c`,
`N = 2^256 + R`, `c = 2^(ie' - 2304)`, `ie' ≤ 2176`, with `CmNear` on `[2^-151, 2^128)`. -/
theorem cmOutIn_spec {v : ℝ} {R ie' : ℕ} (hR : R < 2 ^ 256) (hie : ie' ≤ 2176)
    (hv : |v - (2 ^ 256 + R : ℕ) * (2 : ℝ) ^ ((ie' : ℤ) - 2304)| <
      2 ^ 120 * (2 : ℝ) ^ ((ie' : ℤ) - 2304))
    (hv0 : 0 < v) (hnear : 1 / 2 ^ 151 ≤ v → v < 2 ^ 128 → CmNear v) :
    InN (cmOutIn R ie') v := by
  set N := 2 ^ 256 + R with hNd
  set c := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hcd
  have hc : 0 < c := zpow_pos (by norm_num) _
  have hv' := abs_lt.1 hv
  have hN1 : 2 ^ 256 ≤ N := by omega
  have hN2 : N < 2 ^ 257 := by omega
  have hNr : (N : ℝ) < 2 ^ 257 := by exact_mod_cast hN2
  have hNr1 : (2 : ℝ) ^ 256 ≤ N := by exact_mod_cast hN1
  set WP := (N + 2 ^ 120) / 2 ^ 232 with hWP
  have hW1 : WP * 2 ^ 232 ≤ N + 2 ^ 120 := Nat.div_mul_le_self _ _
  have hW2 : N + 2 ^ 120 < (WP + 1) * 2 ^ 232 := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hWl : WP < 2 ^ 28 := by
    by_contra h
    have : 2 ^ 28 * 2 ^ 232 ≤ WP * 2 ^ 232 := Nat.mul_le_mul_right _ (not_lt.1 h)
    omega
  have c76 : ie' = 2176 → c = 1 / 2 ^ 128 := fun h => by rw [hcd, h]; norm_num
  have c75 : ie' = 2175 → c = 1 / 2 ^ 129 := fun h => by rw [hcd, h]; norm_num
  unfold cmOutIn
  rw [← hNd, ← hWP]
  by_cases hs : 2175 * 2 ^ 28 + 2 ^ 25 - 1 ≤ WP + ie' * 2 ^ 28
  · rw [ite_eq_left hs]
    apply in_inf
    rcases (show ie' = 2176 ∨ (ie' = 2175 ∧ 2 ^ 257 - 2 ^ 232 ≤ N + 2 ^ 120) by
      rcases (show ie' = 2176 ∨ ie' = 2175 ∨ ie' ≤ 2174 by omega) with h | h | h
      · exact .inl h
      · refine .inr ⟨h, ?_⟩
        have : 2 ^ 25 - 1 ≤ WP := by subst h; omega
        have : (2 ^ 25 - 1) * 2 ^ 232 ≤ WP * 2 ^ 232 := Nat.mul_le_mul_right _ this
        omega
      · have : ie' * 2 ^ 28 ≤ 2174 * 2 ^ 28 := Nat.mul_le_mul_right _ h
        omega) with h | ⟨h, hN⟩
    · rw [c76 h] at hv'
      have := hv'.1
      linarith only [this, hNr1]
    · rw [c75 h] at hv'
      have hN' : (2 : ℝ) ^ 257 - 2 ^ 232 ≤ N + 2 ^ 120 := by
        have : ((2 ^ 257 - 2 ^ 232 : ℕ) : ℝ) ≤ ((N + 2 ^ 120 : ℕ) : ℝ) := by exact_mod_cast hN
        push_cast at this; norm_num at this ⊢; linarith only [this]
      have := hv'.1
      linarith only [this, hN']
  rw [ite_eq_right hs]
  -- below `2^128 - 2^102`
  have hvM : v < 2 ^ 128 - 2 ^ 102 := by
    rcases (show ie' = 2175 ∨ ie' ≤ 2174 by omega) with h | h
    · have hN : N + 2 ^ 120 < 2 ^ 257 - 2 ^ 232 := by
        have : WP < 2 ^ 25 - 1 := by subst h; omega
        have : (WP + 1) * 2 ^ 232 ≤ (2 ^ 25 - 1) * 2 ^ 232 := Nat.mul_le_mul_right _ this
        omega
      have hN' : (N : ℝ) + 2 ^ 120 < 2 ^ 257 - 2 ^ 232 := by
        have : ((N + 2 ^ 120 : ℕ) : ℝ) < ((2 ^ 257 - 2 ^ 232 : ℕ) : ℝ) := by exact_mod_cast hN
        push_cast at this; norm_num at this ⊢; linarith only [this]
      rw [c75 h] at hv'
      have := hv'.2
      linarith only [this, hN']
    · have hc' : c ≤ 1 / 2 ^ 130 := by
        rw [hcd, show (1 : ℝ) / 2 ^ 130 = 2 ^ (-130 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h1 := hv'.2
      have h2 : (N : ℝ) * c + 2 ^ 120 * c ≤ (2 ^ 257 + 2 ^ 120) * (1 / 2 ^ 130) := by
        have := mul_le_mul_of_nonneg_left hc' (show (0 : ℝ) ≤ 2 ^ 257 + 2 ^ 120 by positivity)
        nlinarith only [this, hNr, hc]
      norm_num at h2
      linarith only [h1, h2]
  clear hs hWP hW1 hW2 hWl c76 c75
  set a := pfA ie' with ha
  set s := 233 + a with hsd
  set K := (ie' : ℤ) - 2071 + a with hKd
  have hK : (2 : ℝ) ^ K = 2 ^ s * c := by
    rw [hcd, hKd, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; rw [hsd]; push_cast; ring
  have hK0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have hs233 : (2 : ℝ) ^ 233 ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
  have hreg := pfA_cases ie'
  rw [← ha] at hreg
  set T1 := (N + 2 ^ 120) / 2 ^ s with hT1
  set T0 := (N - 2 ^ 120) / 2 ^ s with hT0
  obtain ⟨f1, f2⟩ := trunc_bounds (N + 2 ^ 120) s hc
  obtain ⟨g1, g2⟩ := trunc_bounds (N - 2 ^ 120) s hc
  rw [← hT1] at f1 f2
  rw [← hT0] at g1 g2
  have hNs : ((N - 2 ^ 120 : ℕ) : ℝ) = N - 2 ^ 120 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  push_cast at f1 f2
  rw [hNs] at g1 g2
  -- bounds on the truncations
  have hT1le : T1 ≤ 2 ^ 24 := by
    rw [hT1, Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have : 2 ^ 233 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 257 ≤ 2 ^ 24 * 2 ^ s := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hT01 : T0 ≤ T1 := Nat.div_le_div_right (by omega)
  have hNu1 : (2 : ℝ) ^ 256 * c ≤ N * c := mul_le_mul_of_nonneg_right hNr1 hc.le
  -- the regimes
  have hnorm : a = 0 → 2 ^ 23 ≤ T1 ∧ 2 ^ 23 - 1 ≤ T0 ∧ T0 < 2 ^ 24 := by
    intro h0
    have e : s = 233 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hT1, e, Nat.le_div_iff_mul_le (by positivity)]; omega
    · rw [hT0, e, Nat.le_div_iff_mul_le (by positivity)]; omega
    · rw [hT0, e, Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hsub : 0 < a → T0 < 2 ^ 23 := by
    intro h0
    rw [hT0, Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ 234 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ 257 ≤ 2 ^ 23 * 2 ^ s := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h26 : 26 ≤ a → T1 = 0 := by
    intro h
    rw [hT1]; apply Nat.div_eq_of_lt
    have : 2 ^ 259 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  clear_value T1 T0
  by_cases heq : T1 = T0
  · -- `v` strictly between `T·2^K` and `(T + 1)·2^K`
    rw [ite_eq_left heq, add_zero]
    have lo : (T1 : ℝ) * 2 ^ K < v := by
      rw [hK, heq]; nlinarith only [g1, hv'.1, hc]
    have hi : v < ((T1 : ℝ) + 1) * 2 ^ K := by
      rw [hK]; nlinarith only [f2, hv'.2, hc]
    rcases hreg with ⟨hie1, ha0, hE⟩ | ⟨hie1, ha0, ha26, hE, hK1, hK2⟩
    · obtain ⟨n1, -, n3⟩ := hnorm ha0
      have hKE : K = ((pfE ie' : ℕ) : ℤ) - 149 := by
        rw [hKd, hE, ha0]; push_cast [show 1922 ≤ ie' from hie1]; ring
      have hT24 : T1 < 2 ^ 24 := by omega
      have hw : T1 + pfE ie' * 2 ^ 23 < 0x7f800000 := by
        refine word_top n1 hT24.le ?_
        rw [← hKE]; linarith only [lo, hvM]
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
        linarith only [this, hi]
  · -- a binary32 within the window: `v` is that binary32
    rw [ite_eq_right heq]
    have hT1p : T0 + 1 = T1 := by
      have hlt : T0 < T1 := lt_of_le_of_ne hT01 (Ne.symm heq)
      by_contra hcon
      have : T0 + 2 ≤ T1 := by omega
      have h2 : (T0 + 2 : ℝ) ≤ T1 := by exact_mod_cast this
      have hsc : 0 < (2 : ℝ) ^ s * c := by positivity
      nlinarith only [h2, g2, f1, hsc, hs233, hc]
    have ha26 : a < 26 := by
      by_contra h; exact heq (by have := h26 (by omega); omega)
    have hKlo : -149 ≤ K := by
      rcases hreg with ⟨hie1, ha0, -⟩ | ⟨-, -, -, -, -, hK2⟩
      · rw [hKd, ha0]; push_cast; omega
      · rw [hKd, hK2 (by omega)]
    -- `|v - T₁·2^K| < 2^121·c`
    have hP1 : (T1 : ℝ) * 2 ^ K - 2 ^ 120 * c ≤ N * c := by
      rw [hK]; linarith only [f1]
    have hP2 : (N : ℝ) * c - 2 ^ 120 * c < T1 * 2 ^ K := by
      rw [hK, ← hT1p]; push_cast; linarith only [g2]
    have hd : |(T1 : ℝ) * 2 ^ K - v| ≤ 2 ^ 121 * c := by
      rw [abs_le]; constructor <;> linarith only [hv'.1, hv'.2, hP1, hP2]
    have hsc : 2 ^ 233 * c ≤ (2 : ℝ) ^ K := by
      rw [hK]; exact mul_le_mul_of_nonneg_right hs233 hc.le
    have hT1r : (1 : ℝ) ≤ T1 := by exact_mod_cast (show 1 ≤ T1 by omega)
    have hvK : (2 : ℝ) ^ K / 2 ≤ v := by
      have h1 : (2 : ℝ) ^ K ≤ T1 * 2 ^ K := by nlinarith only [hT1r, hK0]
      linarith only [(abs_le.1 hd).2, h1, hsc, hc]
    have h151 : 1 / 2 ^ 151 ≤ v := by
      have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) hKlo
      rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h1
      linarith only [h1, hvK]
    have hvbig : 2 ^ 121 * c ≤ v / 2 ^ 130 := by
      linarith only [hv'.1, hNu1, hc]
    have hT1M : (T1 : ℝ) * 2 ^ K < 2 ^ 128 := by
      have : (2 : ℝ) ^ 121 * c ≤ 2 ^ 101 := by linarith only [hvbig, hvM]
      linarith only [(abs_le.1 hd).2, hvM, this]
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
    have e : val (ExecFloat.Binary.ofNatBits L : Binary32) = v :=
      hnear h151 (by linarith only [hvM]) _ fL (by rw [vL]; linarith only [hd, hvbig])
    rw [← hLw]
    refine ⟨L, L, hLle, .inr ⟨rfl, rfl⟩, ?_⟩
    rw [← e]
    exact enclX_self fL

end Mathri.Compoundn
