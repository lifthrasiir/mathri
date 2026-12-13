/-
The output word of the accurate path of the correctly rounded `powf` is `RN(v)` (`pfOut_spec`): the
significand's range in each regime (`pfP_bounds`, `pfP_top`), the words of `P·2^K` (`pf_word_normal`,
`pf_word_sub`), and `+∞` from the overflow threshold up.
-/
module

public import Mathri.Pow.F32.CR.AccOut

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-! ## The significand's range -/

private theorem pf_P_le23 {N s : ℕ} (hN2 : N < 2 ^ 129) (hs : 106 ≤ s) :
    (N + 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s ≤ 2 ^ 23 := by
  have hS : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have hH : 2 ^ 105 ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h129 : 2 ^ 129 ≤ 2 ^ 23 * 2 ^ s := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
  omega

/-- The significand lies between `N` rounded half up from both ends of the window. -/
private theorem pfP_between {N s : ℕ} (hN : 2 ^ 24 ≤ N) (hs : 105 ≤ s) :
    (N - 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s ≤ pfP N s ∧ pfP N s ≤ (N + 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s := by
  unfold pfP
  rw [pfR_eq _ (by omega), pfR_eq _ (by omega)]
  split_ifs with h
  · exact ⟨by rw [h], le_refl _⟩
  · obtain ⟨hP, -⟩ := pf_win (by omega) hN h
    generalize (N + 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s = A at hP ⊢
    generalize (N - 2 ^ 24 + 2 ^ (s - 1)) / 2 ^ s = B at hP ⊢
    omega

private theorem pfP_bounds {N ie' : ℕ} (hN1 : 2 ^ 128 ≤ N) (hN2 : N < 2 ^ 129) :
    pfP N (105 + pfA ie') ≤ 2 ^ 24 ∧ (1922 ≤ ie' → 2 ^ 23 ≤ pfP N (105 + pfA ie')) ∧
      (ie' < 1922 → pfP N (105 + pfA ie') ≤ 2 ^ 23) ∧
      (26 ≤ pfA ie' → pfP N (105 + pfA ie') = 0) := by
  obtain ⟨b1, b2⟩ := pfP_between (s := 105 + pfA ie') (by omega : 2 ^ 24 ≤ N) (by omega)
  have hreg := pfA_cases ie'
  refine ⟨b2.trans (pf_P_le hN2 (by omega) _ (le_refl _)), fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have ha : pfA ie' = 0 := by rcases hreg with ⟨-, h0, -⟩ | ⟨h1, -⟩ <;> omega
    rw [ha] at b1 ⊢; exact le_trans (pf_P_ge hN1) b1
  · have ha : 0 < pfA ie' := by rcases hreg with ⟨h1, -⟩ | ⟨-, h0, -⟩ <;> omega
    exact b2.trans (pf_P_le23 hN2 (by omega))
  · have := pf_P_zero hN2 (s := 105 + pfA ie') (by omega) _ (le_refl _)
    omega

/-- At the top binade, from `2^129 - 2^104 - 2^23` up, the significand is `2^24`. -/
private theorem pfP_top {N : ℕ} (hN1 : 2 ^ 129 - 2 ^ 104 - 2 ^ 23 ≤ N) (hN2 : N < 2 ^ 129) :
    pfP N 105 = 2 ^ 24 := by
  obtain ⟨b1, b2⟩ := pfP_between (s := 105) (by omega : 2 ^ 24 ≤ N) (by omega)
  have h1 : (N + 2 ^ 24 + 2 ^ (105 - 1)) / 2 ^ 105 ≤ 2 ^ 24 := pf_P_le hN2 (by omega) _ (le_refl _)
  have e : (2 : ℕ) ^ (105 - 1) = 2 ^ 104 := rfl
  rw [e] at b1 b2 h1
  have h2 : 2 ^ 24 ≤ (N + 2 ^ 24 + 2 ^ 104) / 2 ^ 105 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]; omega
  have h3 : 2 ^ 24 - 1 ≤ (N - 2 ^ 24 + 2 ^ 104) / 2 ^ 105 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]; omega
  unfold pfP
  rw [pfR_eq _ (by omega), pfR_eq _ (by omega), e]
  generalize (N + 2 ^ 24 + 2 ^ 104) / 2 ^ 105 = A at h1 h2 ⊢
  generalize (N - 2 ^ 24 + 2 ^ 104) / 2 ^ 105 = B at h3 b1 ⊢
  split_ifs <;> omega

/-! ## The word -/

/-- The word `P + E·2^23` of `P·2^K`: normal with `2^23 ≤ P ≤ 2^24`, `E + 2 + ⌊P/2^24⌋ ≤ 255`... -/
private theorem pf_word_normal {P E : ℕ} (h1 : 2 ^ 23 ≤ P) (h2 : P ≤ 2 ^ 24) (hE : P + E * 2 ^ 23 < 0x7f800000) :
    Fin32 (ExecFloat.Binary.ofNatBits (P + E * 2 ^ 23) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (P + E * 2 ^ 23) : Binary32) =
        P * (2 : ℝ) ^ ((E : ℤ) - 149) := by
  rcases Nat.lt_or_ge P (2 ^ 24) with h | h
  · obtain ⟨hf, hv⟩ := val32_ofNatBits_normal false (E + 1) (P - 2 ^ 23) (by omega) (by omega) (by omega)
    rw [show (if false = true then 2 ^ 31 else 0) + (E + 1) * 2 ^ 23 + (P - 2 ^ 23) = P + E * 2 ^ 23 by
      simp only [Bool.false_eq_true, ite_false]; omega] at hf hv
    refine ⟨hf, ?_⟩
    rw [hv, show 2 ^ 23 + (P - 2 ^ 23) = P by omega]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    congr 1; push_cast; ring_nf
  · have hP : P = 2 ^ 24 := by omega
    subst hP
    obtain ⟨hf, hv⟩ := val32_ofNatBits_normal false (E + 2) 0 (by omega) (by omega) (by norm_num)
    rw [show (if false = true then 2 ^ 31 else 0) + (E + 2) * 2 ^ 23 + 0 = 2 ^ 24 + E * 2 ^ 23 by
      simp only [Bool.false_eq_true, ite_false]; omega] at hf hv
    refine ⟨hf, ?_⟩
    rw [hv]
    simp only [Bool.false_eq_true, ite_false, one_mul, add_zero]
    rw [show ((E + 2 : ℕ) : ℤ) - 150 = ((E : ℤ) - 149) + 1 by push_cast; ring, zpow_add_one₀ (by norm_num)]
    push_cast; ring

/-- The word `P ≤ 2^23` of `P·2^-149`. -/
private theorem pf_word_sub {P : ℕ} (h : P ≤ 2 ^ 23) :
    Fin32 (ExecFloat.Binary.ofNatBits P : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits P : Binary32) = P * (2 : ℝ) ^ (-149 : ℤ) := by
  rcases Nat.lt_or_ge P (2 ^ 23) with h' | h'
  · have hb := toNatBits_ofNatBits32 P (by omega)
    refine ⟨(fin_iff_word _).2 (by rw [hb]; omega), ?_⟩
    rw [val_of_word_sub _ (by rw [hb]; omega), hb, Nat.mod_eq_of_lt h',
      show P / 2 ^ 31 = 0 by omega]
    simp
  · have hP : P = 2 ^ 23 + 0 * 2 ^ 23 := by omega
    rw [hP]
    have := pf_word_normal (P := 2 ^ 23) (E := 0) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨this.1, ?_⟩
    rw [this.2]; push_cast; norm_num

set_option maxHeartbeats 400000 in
/-- **The output word is `RN(v)`**, for `v > 0` within `2^23` units of `N·2^(ie-128)`, `ie ≤ 128`,
with `PowFar` on `[2^-151, 2^128]`. -/
theorem pfOut_spec {v : ℝ} {N ie' : ℕ} (hN1 : 2 ^ 128 ≤ N) (hN2 : N < 2 ^ 129) (hie : ie' ≤ 2176)
    (hv : |v - N * (2 : ℝ) ^ ((ie' : ℤ) - 2176)| ≤ 2 ^ 23 * (2 : ℝ) ^ ((ie' : ℤ) - 2176))
    (hv0 : 0 < v) (hfar : 1 / 2 ^ 151 ≤ v → v ≤ 2 ^ 128 → PowFar v) :
    pfOut N ie' < 2 ^ 31 ∧ RN32 (ExecFloat.Binary.ofNatBits (pfOut N ie')) v := by
  refine ⟨by unfold pfOut; omega, ?_⟩
  have hinf : infOf32 v = ExecFloat.Binary.ofNatBits 0x7f800000 := by
    unfold infOf32; rw [ite_eq_right (not_lt.2 hv0.le)]
  obtain ⟨pb1, pb2, pb3, pb4⟩ := pfP_bounds (ie' := ie') hN1 hN2
  have hreg := pfA_cases ie'
  set P := pfP N (105 + pfA ie') with hPd
  unfold RN32
  rw [abs_of_pos hv0]
  have hv' := abs_le.1 hv
  set u := (2 : ℝ) ^ ((ie' : ℤ) - 2176) with hud
  have hu : 0 < u := zpow_pos (by norm_num) _
  have hNr2 : (N : ℝ) < 2 ^ 129 := by exact_mod_cast hN2
  have hNu2 : N * u ≤ 2 ^ 129 * u := mul_le_mul_of_nonneg_right hNr2.le hu.le
  constructor
  · intro hov
    have hov128 : ovf32 ≤ 2 ^ 128 := by rw [ovf32_def]; norm_num
    have hr := pf_round hN1 hN2 hv (fun h => hfar h (by linarith only [hov, hov128]))
    have hmx := roundAt_le_max32 hov
    rw [hr] at hmx
    rw [← hPd] at hr hmx
    rcases hreg with ⟨hie1, ha0, hE⟩ | ⟨hie1, ha0, ha26, hE, hK1, hK2⟩
    · -- normal
      rw [ha0] at hr hmx
      have hP1 := pb2 hie1
      have hPr : (2 : ℝ) ^ 23 ≤ P := by exact_mod_cast hP1
      have hlt : P + pfE ie' * 2 ^ 23 < 0x7f800000 := by
        rw [hE]
        by_contra hc
        -- then `P·2^K ≥ 2^128`
        have hK : (128 : ℤ) ≤ (ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ) + 23 ∨
            ((ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ) = 104 ∧ P = 2 ^ 24) := by omega
        have hmx' : (P : ℝ) * 2 ^ ((ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ)) < 2 ^ 128 := by
          rw [max32_def] at hmx; linarith only [hmx]
        rcases hK with hK | ⟨hK, hP⟩
        · have : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (23 : ℤ) * 2 ^ ((ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2 := mul_le_mul_of_nonneg_right hPr (zpow_pos (by norm_num : (0 : ℝ) < 2) ((ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ))).le
          norm_num at this h2 hmx'
          linarith only [this, h2, hmx']
        · rw [hK, hP] at hmx'; norm_num at hmx'
      have hw : pfOut N ie' = P + pfE ie' * 2 ^ 23 := by
        unfold pfOut; rw [← hPd]; omega
      obtain ⟨hf, hval⟩ := pf_word_normal hP1 pb1 hlt
      rw [hw, hr]
      refine ⟨hf, ?_⟩
      rw [hval, hE, show ((ie' - 1922 : ℕ) : ℤ) - 149 = (ie' : ℤ) - 2071 + ((0 : ℕ) : ℤ) by
        push_cast [show 1922 ≤ ie' from hie1]; ring]
    · -- subnormal
      have hP23 := pb3 hie1
      have hw : pfOut N ie' = P := by unfold pfOut; rw [← hPd, hE]; omega
      obtain ⟨hf, hval⟩ := pf_word_sub hP23
      rw [hw, hr]
      refine ⟨hf, ?_⟩
      rw [hval]
      rcases Nat.lt_or_ge (pfA ie') 26 with h | h
      · rw [hK2 (by omega)]
      · rw [pb4 h]; simp
  · intro hov
    rw [hinf]
    refine congrArg _ ?_
    -- `ie ≥ 127`
    have hie2 : 2175 ≤ ie' := by
      by_contra hc
      have hu4 : u ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h1 : v ≤ (2 ^ 129 + 2 ^ 23) * u := by linarith only [hv'.2, hNu2]
      have h2 := mul_le_mul_of_nonneg_left hu4 (by norm_num : (0 : ℝ) ≤ 2 ^ 129 + 2 ^ 23)
      rw [ovf32_def] at hov
      norm_num at h2 hov
      linarith only [h1, h2, hov]
    have hE : pfE ie' = ie' - 1922 := by unfold pfE; rw [ite_eq_left (by omega)]
    have hie1 : 1922 ≤ ie' := by omega
    have hP1 := pb2 hie1
    unfold pfOut; rw [← hPd, hE]
    rcases (show ie' = 2175 ∨ ie' = 2176 by omega) with h | h
    · have hu2 : u = 1 / 2 := by rw [hud, h]; norm_num
      have hNlo : (2 : ℝ) ^ 129 - 2 ^ 104 - 2 ^ 23 ≤ N := by
        have a := hv'.2
        rw [hu2] at a
        rw [ovf32_def] at hov
        linarith only [a, hov]
      have hNlo' : 2 ^ 129 - 2 ^ 104 - 2 ^ 23 ≤ N := by
        have : ((2 ^ 129 - 2 ^ 104 - 2 ^ 23 : ℕ) : ℝ) ≤ N := by norm_num at hNlo ⊢; linarith only [hNlo]
        exact_mod_cast this
      have ha : pfA ie' = 0 := by unfold pfA; rw [ite_eq_left (by omega)]
      rw [hPd, ha, pfP_top hNlo' hN2, h]; norm_num
    · rw [h]; omega

end Mathri.Pow
