/-
**The accurate path of the binary64 `log10p1_cr` for `0 < |x| < 3·2^-1022` rounds right**
(`lgpTSub_spec`, axiom `Mathri.TMD.log10p1_tmd`): `a = |x| = n·2^-1074` with `n < 2^54`, and
`n·Cs·2^-1202` lies within `2^-124·|y|` below `|y| = |log10(1 + x)|`, so rounding it half up on the
grid of `2^-1074` gives `RN(|y|)` (`Mathri.Exp2.rn_of_halfUp`).
-/
module

public import Mathri.Log10p1.F64.CR.Tiny
public import Mathri.Log10p1.F64.CR.TMD
import Mathri.Exp2.F64.CR.AccOut
import Mathri.Log1p.Real
import Mathri.Log10p1.Real
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EndsZ
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The sign of a finite `x` from its word. -/
theorem lgp_sgn {x : Binary64} (hx : Fin64 x) :
    val x = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * |val x| := by
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hs : arcS (ExecFloat.Binary.toNatBits x) = false := by
      unfold arcS; simp only [decide_eq_false_iff_not]; omega
    rw [hs, abs_of_nonneg (s0 h)]; simp
  · have hs : arcS (ExecFloat.Binary.toNatBits x) = true := by
      unfold arcS; simp only [decide_eq_true_eq]; omega
    rw [hs, abs_of_nonpos (s1 (by omega))]; simp

/-- `σ·u` rounds as `u`, with the sign outside. -/
theorem lgp_roundAt_sgn (s : Bool) (u : ℝ) :
    Model.roundAt fmt ((if s then -1 else 1) * u) = (if s then -1 else 1) * Model.roundAt fmt u := by
  cases s
  · simp
  · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]

/-- The axiom at `σ·y`. -/
theorem lgp_tmd_sgn {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hne : ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10p1HardX) (s : Bool) :
    Model.roundAt fmt ((if s then -1 else 1) * l10p1 (val x) - |l10p1 (val x)| / 2 ^ 118) =
      Model.roundAt fmt ((if s then -1 else 1) * l10p1 (val x) + |l10p1 (val x)| / 2 ^ 118) := by
  have h := Mathri.TMD.log10p1_tmd.1 x hx h1 hne
  unfold Mathri.TMD.log10p1B at h
  cases s
  · simpa using h
  · simp only [ite_true, neg_one_mul]
    rw [show -l10p1 (val x) - |l10p1 (val x)| / 2 ^ 118 = -(l10p1 (val x) + |l10p1 (val x)| / 2 ^ 118) by
      ring, show -l10p1 (val x) + |l10p1 (val x)| / 2 ^ 118 = -(l10p1 (val x) - |l10p1 (val x)| / 2 ^ 118) by
      ring, Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, h]

/-- `|x| = n·2^-1074` for `|x| < 3·2^-1022`. -/
theorem lgpTn_val {x : Binary64} (hx : Fin64 x) (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 3 * 2 ^ 52) :
    |val x| = (lgpTn (ExecFloat.Binary.toNatBits x) : ℝ) * 2 ^ (-1074 : ℤ) ∧
      lgpTn (ExecFloat.Binary.toNatBits x) < 2 ^ 54 := by
  rw [abs_val_word hx]
  set ax := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hax
  unfold lgpTn wordVal
  rw [← hax]
  by_cases h1 : ax < 2 ^ 52
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    exact ⟨rfl, by omega⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  unfold wordAbs
  by_cases h2 : ax < 2 ^ 53
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), show ax / 2 ^ 52 = 1 by omega,
      show 2 ^ 52 + ax % 2 ^ 52 = ax by omega]
    exact ⟨by norm_num, by omega⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), show ax / 2 ^ 52 = 2 by omega]
    refine ⟨?_, by omega⟩
    rw [Nat.cast_sub (by omega), show ((2 ^ 52 + ax % 2 ^ 52 : ℕ) : ℝ) = (ax : ℝ) - 2 ^ 52 by
      rw [show 2 ^ 52 + ax % 2 ^ 52 = ax - 2 ^ 52 by omega, Nat.cast_sub (by omega)]; norm_num]
    push_cast
    rw [show (2 : ℝ) ^ (-1073 : ℤ) = 2 * 2 ^ (-1074 : ℤ) by norm_num]
    ring

/-- **`n·Cs·2^-1202` for `0 < |x| < 3·2^-1022`**: it lies within `2^-124·s` below
`s = |log10p1 x|`, `s < 2^-1020`, `log10p1 x` has the sign of `x`, and `n·Cs < 2^181`. -/
theorem lgpTS_near {x : Binary64} (hx : Fin64 x)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 3 * 2 ^ 52) (h0 : val x ≠ 0) :
    0 < |l10p1 (val x)| ∧ |l10p1 (val x)| < 1 / 2 ^ 1020 ∧
      l10p1 (val x) = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * |l10p1 (val x)| ∧
      |l10p1 (val x)| - |l10p1 (val x)| / 2 ^ 124 ≤
        ((lgpTn (ExecFloat.Binary.toNatBits x) * iC128s : ℕ) : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) ∧
      ((lgpTn (ExecFloat.Binary.toNatBits x) * iC128s : ℕ) : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) ≤
        |l10p1 (val x)| ∧
      lgpTn (ExecFloat.Binary.toNatBits x) * iC128s < 2 ^ 54 * 2 ^ 127 := by
  obtain ⟨hav, hn54⟩ := lgpTn_val hx h3
  have hsg := lgp_sgn hx
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hw := toNatBits_lt64 x
  set n := lgpTn w with hnd
  set a := |val x| with had
  have ha0 : 0 < a := abs_pos.2 h0
  have haS : a < 1 / 2 ^ 1020 := by
    have : (n : ℝ) < 2 ^ 54 := by exact_mod_cast hn54
    rw [hav]; have e : (1 : ℝ) / 2 ^ 1020 = 2 ^ 54 * 2 ^ (-1074 : ℤ) := by norm_num
    rw [e]; exact mul_lt_mul_of_pos_right this (by positivity)
  set σ : ℝ := if arcS w then -1 else 1 with hσ
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  -- `s = σ·y` against `c·a`
  have hc := c_mem
  set c := 1 / Real.log 10 with hcd
  have hF : l10p1 (val x) = Real.log (1 + val x) * c := l10p1_eq _
  have hl := Mathri.Log1p.log1p_lin (x := val x) (by rw [← had]; linarith only [haS])
  have hx2 : (val x) ^ 2 = a ^ 2 := by rw [had, sq_abs]
  rw [hx2] at hl
  set s := σ * l10p1 (val x) with hsd
  have hsx : s - c * a = c * (σ * (Real.log (1 + val x) - val x)) := by
    rw [hsd, hF]
    have : σ * val x = a := by rw [hsg, ← mul_assoc, hσ2, one_mul]
    linear_combination c * this
  have hsa : |s - c * a| ≤ c * (2 * a ^ 2) := by
    rw [hsx, abs_mul, abs_of_pos (by linarith only [hc.1] : (0 : ℝ) < c), abs_mul, hσ1, one_mul]
    exact mul_le_mul_of_nonneg_left hl (by linarith only [hc.1])
  obtain ⟨sa1, sa2⟩ := abs_le.1 hsa
  have ha2 : a ^ 2 ≤ a / 2 ^ 1020 := by
    rw [sq]; exact (mul_le_mul_of_nonneg_left haS.le ha0.le).trans_eq (by ring)
  have hs0 : 0 < s := by nlinarith only [sa1, ha2, ha0, hc.1, hc.2]
  have hsabs : |l10p1 (val x)| = s := by
    rw [← abs_of_pos hs0, hsd, abs_mul, hσ1, one_mul]
  -- `z = N·2^-1202`
  obtain ⟨k1, k2⟩ := iC128s_mem
  rw [← hcd] at k1 k2
  set N := n * iC128s with hNd
  have hNa : (N : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) = a * (iC128s / 2 ^ 128) := by
    rw [hNd, hav]; push_cast
    rw [show (2 : ℝ) ^ (-1202 : ℤ) = 2 ^ (-1074 : ℤ) / 2 ^ 128 by norm_num]; ring
  have hz2 : (N : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) ≤ s := by
    rw [hNa]
    have := mul_le_mul_of_nonneg_left k1 ha0.le
    nlinarith only [this, sa1, ha2, ha0, hc.2]
  have hz1 : s - s / 2 ^ 124 ≤ (N : ℝ) * 2 ^ ((-1074 : ℤ) - (128 : ℕ)) := by
    rw [hNa]
    have := mul_le_mul_of_nonneg_left k2 ha0.le
    have h4 : s ≤ c * a + c * (2 * (a / 2 ^ 1020)) := by nlinarith only [sa2, ha2, hc.1]
    have h5 : (0 : ℝ) ≤ s / 2 ^ 124 := by positivity
    have h6 : c * a / 2 ^ 124 - 9 / 2 ^ 130 * a - c * (2 * (a / 2 ^ 1020)) ≥ 0 := by
      have : (0 : ℝ) ≤ a * (c / 2 ^ 124 - 9 / 2 ^ 130 - c * 2 / 2 ^ 1020) := by
        refine mul_nonneg ha0.le ?_; nlinarith only [hc.1]
      linarith only [this]
    have h7 : c * a / 2 ^ 124 ≤ s / 2 ^ 124 + c * (2 * (a / 2 ^ 1020)) := by
      nlinarith only [sa1, ha2, hc.1, hc.2, ha0]
    nlinarith only [this, h4, h6, h7]
  have hs1 : s < 1 / 2 ^ 1020 := by nlinarith only [sa2, ha2, haS, hc.2, ha0]
  have hy : l10p1 (val x) = σ * s := by rw [hsd, ← mul_assoc, hσ2, one_mul]
  have hC : iC128s < 2 ^ 127 := by unfold iC128s; norm_num
  rw [hsabs]
  exact ⟨hs0, hs1, hy, hz1, hz2, Nat.mul_lt_mul_of_lt_of_le hn54 hC.le (by norm_num)⟩

/-- **The accurate path for `0 < |x| < 3·2^-1022` is `RN(log10p1 x)`.** -/
theorem lgpTSub_spec {x : Binary64} (hx : Fin64 x)
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 3 * 2 ^ 52) (h0 : val x ≠ 0) :
    Fin64 (ExecFloat.Binary.ofNatBits (lgpTSub (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lgpTSub (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (l10p1 (val x)) := by
  obtain ⟨hs0, hs1, hy, hz1, hz2, hNlt⟩ := lgpTS_near hx h3 h0
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hw := toNatBits_lt64 x
  set s := |l10p1 (val x)| with hsd
  set σ : ℝ := if arcS w then -1 else 1 with hσ
  set N := lgpTn w * iC128s with hNd
  have h1 : -1 < val x := by
    by_contra hc
    have : 1 ≤ |val x| := by rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨hav, hn54⟩ := lgpTn_val hx h3
    have : (lgpTn w : ℝ) < 2 ^ 54 := by exact_mod_cast hn54
    have e : (lgpTn w : ℝ) * 2 ^ (-1074 : ℤ) < 1 := by
      calc (lgpTn w : ℝ) * 2 ^ (-1074 : ℤ) < 2 ^ 54 * 2 ^ (-1074 : ℤ) :=
            mul_lt_mul_of_pos_right this (by positivity)
        _ ≤ 1 := by norm_num
    linarith
  -- the rounding
  have ht := lgp_tmd_sgn hx h1 (by
    intro e; rw [← hwd] at e; rw [e] at h3; unfold Mathri.TMD.log10p1HardX at h3; norm_num at h3)
    (arcS w)
  have hσF : σ * l10p1 (val x) = s := by
    rw [hy, ← mul_assoc, hσ]; split_ifs <;> norm_num
  rw [← hσ, hσF] at ht
  set Q := (N + 2 ^ (128 - 1)) / 2 ^ 128 with hQd
  have hQ53 : Q ≤ 2 ^ 53 := by
    rw [hQd, Nat.div_le_iff_le_mul_add_pred (by positivity)]
    omega
  have hrn := Mathri.Exp2.rn_of_halfUp (s := s) (N := N) (k := 128) (Q := Q) (e := -1074) hs0
    (by norm_num) hz1 hz2 rfl hQ53 le_rfl (Or.inl rfl) (by
      calc s < 1 / 2 ^ 1020 := hs1
        _ = 2 ^ ((-1074 : ℤ) + 54) := by norm_num) ht
  -- the word
  have hsb : w / 2 ^ 63 = 0 ∨ w / 2 ^ 63 = 1 := by omega
  have hword : lgpTSub w = (if w / 2 ^ 63 = 1 then 2 ^ 63 else 0) + 0 * 2 ^ 52 + Q := by
    have e : lgpTSub w = Q + w / 2 ^ 63 * 2 ^ 63 := rfl
    rw [e]; rcases hsb with h | h <;> rw [h] <;> norm_num; ring
  rw [hword]
  obtain ⟨hf, hval⟩ := val_ofNatBits_grid (decide (w / 2 ^ 63 = 1)) 0 Q hQ53 (by norm_num)
    (Or.inl rfl)
  simp only [decide_eq_true_eq] at hf hval
  refine ⟨hf, ?_⟩
  rw [hval]
  rw [hy, hσ, lgp_roundAt_sgn, hrn]
  have hS : arcS w = decide (w / 2 ^ 63 = 1) := by
    unfold arcS; rcases hsb with h | h <;> simp <;> omega
  rw [hS]
  simp

end Mathri.Log10p1
