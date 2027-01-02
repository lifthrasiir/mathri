/-
Rounding a binary64 approximation `y` to binary32 in round-to-nearest, with a test on the word of `y`:
where its low 29 bits, the place of `|y|` between two binary32 in a row, are away from the midpoint, every real within
`2^-42` of `y`, relatively, rounds as `y` does (`mid_rn`).
-/
module

public import Mathri.F64.Cvt
public import Mathri.F32.Grid
import Mathri.F32.RoundNear
import Mathri.F64.Word
import Mathri.F64.EndsZ
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `y`, of the word `b`, is not near a midpoint of binary32. -/
def midOK (b : BitVec 64) : Bool :=
  decide ((0x1fff#32).toNat < ((b.setWidth 32 + 0xf0001000#32) &&& 0x1fffffff#32).toNat)

private theorem midOK_iff {n : ℕ} (h : midOK (BitVec.ofNat 64 n) = true) :
    n % 2 ^ 29 + 2 ^ 12 < 2 ^ 28 ∨ 2 ^ 28 + 2 ^ 12 ≤ n % 2 ^ 29 := by
  have h := of_decide_eq_true h
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    show (0x1fffffff#32).toNat = 2 ^ 29 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (BitVec.ofNat 64 n).toNat = n % 2 ^ 64 from BitVec.toNat_ofNat _ _,
    show (0xf0001000#32).toNat = 0xf0001000 from rfl] at h
  omega

/-- A real within `2^12` units of a binary64 away from a midpoint rounds to the binary32 next to it: `M` is
    the
significand of the binary64, `u` its unit, `K` the exponent of the unit of the binary32 in its binade. -/
private theorem round_at {M : ℕ} {u Z : ℝ} {K : ℤ} (hu : u = 2 ^ (K - 29)) (hK : -147 ≤ K)
    (hM1 : 2 ^ 52 ≤ M)
    (hM2 : M < 2 ^ 53) (hr : M % 2 ^ 29 + 2 ^ 12 < 2 ^ 28 ∨ 2 ^ 28 + 2 ^ 12 ≤ M % 2 ^ 29)
    (hZ : |Z - M * u| < 2 ^ 12 * u) :
    Model.roundAt F32.fmt Z = ((M / 2 ^ 29 + if M % 2 ^ 29 < 2 ^ 28 then 0 else 1 : ℕ) : ℝ) * 2 ^ K := by
  set N := M / 2 ^ 29 + if M % 2 ^ 29 < 2 ^ 28 then 0 else 1 with hN
  have u0 : 0 < u := hu ▸ zpow_pos (by norm_num) _
  have eK : (2 : ℝ) ^ K = 2 ^ 29 * u := by
    rw [hu, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have hN24 : N ≤ 2 ^ 24 := by rw [hN]; split_ifs <;> omega
  have e52 : (2 : ℝ) ^ (K + 23) = 2 ^ 52 * u := by
    rw [zpow_add₀ (by norm_num), eK]
    norm_num
    ring
  obtain ⟨hZ1, hZ2⟩ := abs_lt.1 hZ
  have hM1' : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast hM1
  have hM2' : (M : ℝ) + 1 ≤ 2 ^ 53 := by exact_mod_cast hM2
  have a1 := mul_le_mul_of_nonneg_right hM1' u0.le
  have a2 := mul_le_mul_of_nonneg_right hM2' u0.le
  rw [add_mul] at a2
  by_cases hlow : 2 ^ 52 * u ≤ Z
  · have hmul : ∃ m : ℤ, Model.roundAt F32.fmt Z = m * 2 ^ K := by
      refine roundAt_mul_of_binade (by omega) (e52 ▸ hlow) ?_
      rw [show K + 25 = K + 23 + 2 by ring, zpow_add₀ (by norm_num), e52]
      norm_num
      linarith only [hZ2, a2, u0]
    have hg : OnGrid (((N : ℤ) : ℝ) * 2 ^ K) := by
      rcases hN24.eq_or_lt with h | h
      · refine ⟨2 ^ 23, K + 1, ?_, by norm_num, by omega⟩
        rw [h, zpow_add_one₀ (by norm_num)]; push_cast; ring
      · exact ⟨N, K, rfl, by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h, by omega⟩
    have hd : |Z - ((N : ℤ) : ℝ) * 2 ^ K| < 2 ^ K / 2 := by
      have e : M = M / 2 ^ 29 * 2 ^ 29 + M % 2 ^ 29 := by omega
      have e' : (M : ℝ) = ((M / 2 ^ 29 : ℕ) : ℝ) * 2 ^ 29 + ((M % 2 ^ 29 : ℕ) : ℝ) := by
        exact_mod_cast e
      have hq : M % 2 ^ 29 < 2 ^ 29 := Nat.mod_lt _ (by norm_num)
      rw [abs_lt, eK, hN]
      generalize M / 2 ^ 29 = q at e' ⊢
      generalize M % 2 ^ 29 = r at e' hr hq ⊢
      rw [e'] at hZ1 hZ2
      split_ifs with h
      · have h1 : (r : ℝ) + 2 ^ 12 + 1 ≤ 2 ^ 28 := by
          exact_mod_cast (show r + 2 ^ 12 + 1 ≤ 2 ^ 28 by omega)
        have b := mul_le_mul_of_nonneg_right h1 u0.le
        have c : (0 : ℝ) ≤ r * u := by positivity
        rw [add_mul, add_mul] at b
        rw [add_mul] at hZ1 hZ2
        push_cast
        constructor <;> nlinarith only [hZ1, hZ2, b, c, u0]
      · have h1 : (2 : ℝ) ^ 28 + 2 ^ 12 ≤ r := by exact_mod_cast (show 2 ^ 28 + 2 ^ 12 ≤ r by omega)
        have h2 : (r : ℝ) + 1 ≤ 2 ^ 29 := by exact_mod_cast hq
        have b := mul_le_mul_of_nonneg_right h1 u0.le
        have c := mul_le_mul_of_nonneg_right h2 u0.le
        rw [add_mul] at b c
        rw [add_mul] at hZ1 hZ2
        push_cast
        constructor <;> nlinarith only [hZ1, hZ2, b, c, u0]
    exact_mod_cast roundAt_eq_of_near hmul hg hd
  · -- just below the binade: the power of two at its start
    have hlt := not_le.1 hlow
    have hM : M < 2 ^ 52 + 2 ^ 12 := by
      by_contra h
      have h' : (2 : ℝ) ^ 52 + 2 ^ 12 ≤ M := by exact_mod_cast not_lt.1 h
      have b := mul_le_mul_of_nonneg_right h' u0.le
      rw [add_mul] at b
      linarith only [hZ1, b, hlt]
    have hNe : N = 2 ^ 23 := by rw [hN]; split_ifs <;> omega
    have eN : (N : ℝ) * 2 ^ K = 2 ^ (K + 23) := by
      rw [hNe, zpow_add₀ (by norm_num)]; push_cast; norm_num; ring
    rw [eN]
    have eK1 : (2 : ℝ) ^ (K - 1) = 2 ^ 28 * u := by
      rw [zpow_sub_one₀ (by norm_num), eK]; ring
    have hmul : ∃ m : ℤ, Model.roundAt F32.fmt Z = m * 2 ^ (K - 1) := by
      refine roundAt_mul_of_binade (by omega) ?_ ?_
      · rw [show K - 1 + 23 = K + 23 - 1 by ring, zpow_sub_one₀ (by norm_num), e52]
        linarith only [hZ1, a1, u0]
      · rw [show K - 1 + 25 = K + 23 + 1 by ring, zpow_add_one₀ (by norm_num), e52]
        linarith only [hlt, u0]
    refine roundAt_eq_pow (by omega) (by omega) hmul ?_
    rw [e52, eK1, abs_lt]
    constructor <;> linarith only [hZ1, a1, hlt, u0]

/-- **`(float)y` rounds `Y`** where the test passes, for a `y` within `2^-42` of `Y`. -/
theorem mid_rn {y : Binary64} {Y : ℝ} (fy : F64.Fin64 y) (h1 : (2 : ℝ) ^ (-120 : ℤ) ≤ |Y|)
    (h2 : |Y| ≤ 2 ^ (126 : ℤ)) (he : |F64.val y - Y| ≤ 1 / 2 ^ 42 * |Y|)
    (hc : midOK (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) = true) :
    F32.Fin32 (F64.rndF y) ∧ F32.val (F64.rndF y) = Model.roundAt F32.fmt Y := by
  have hY0 := abs_nonneg Y
  have t1 := abs_sub_abs_le_abs_sub (F64.val y) Y
  have t2 := abs_sub_abs_le_abs_sub Y (F64.val y)
  rw [abs_sub_comm] at t2
  have s1 : 1 / 2 ^ 42 * |Y| ≤ 1 / 2 * |Y| := mul_le_mul_of_nonneg_right (by norm_num) hY0
  have p1 : (2 : ℝ) ^ (-120 : ℤ) = 2 * 2 ^ (-121 : ℤ) := by
    rw [show (-120 : ℤ) = -121 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have p2 : (2 : ℝ) ^ (127 : ℤ) = 2 * 2 ^ (126 : ℤ) := by
    rw [show (127 : ℤ) = 126 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have q1 : (0 : ℝ) < 2 ^ (126 : ℤ) := zpow_pos (by norm_num) _
  have al : (2 : ℝ) ^ (-121 : ℤ) ≤ |F64.val y| := by linarith only [t2, he, s1, h1, p1]
  have ah : |F64.val y| ≤ 2 ^ (127 : ℤ) := by linarith only [t1, he, s1, h2, p2, q1]
  obtain ⟨fr, vr⟩ := F64.rnd_spec fy ah
  refine ⟨fr, vr.trans ?_⟩
  set b := ExecFloat.Binary.toNatBits y with hb
  have vb : |F64.val y| = F64.wordVal (b % 2 ^ 63) := F64.abs_val_word fy
  set m := b % 2 ^ 63 with hm
  -- the binade
  have hE : 902 ≤ m / 2 ^ 52 := by
    by_contra h
    have hlt : m < 902 * 2 ^ 52 := by omega
    have := F64.wordVal_lt hlt
    rw [← vb, show F64.wordVal (902 * 2 ^ 52) = 2 ^ (-121 : ℤ) by
      norm_num [F64.wordVal, F64.wordAbs]] at this
    exact absurd al (not_le.2 this)
  set M := 2 ^ 52 + m % 2 ^ 52 with hM
  set K : ℤ := ((m / 2 ^ 52 : ℕ) : ℤ) - 1046 with hKd
  set u : ℝ := 2 ^ (K - 29) with hu
  have hK : -147 ≤ K := by omega
  have ea : |F64.val y| = M * u := by
    have hn : 2 ^ 52 ≤ m := by omega
    rw [vb, F64.wordVal, ite_eq_right (not_lt.2 hn), F64.wordAbs, hu, hKd, hM]
    congr 2
    omega
  have hr : M % 2 ^ 29 + 2 ^ 12 < 2 ^ 28 ∨ 2 ^ 28 + 2 ^ 12 ≤ M % 2 ^ 29 := by
    have e : M % 2 ^ 29 = b % 2 ^ 29 := by omega
    rw [e]; exact midOK_iff hc
  have hM1 : 2 ^ 52 ≤ M := by omega
  have hM2 : M < 2 ^ 53 := by omega
  have u0 : 0 < u := zpow_pos (by norm_num) _
  -- the error is below `2^12` units
  have herr : |F64.val y - Y| < 2 ^ 12 * u := by
    have hMu : (M : ℝ) * u ≤ 2 ^ 53 * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hM2.le) u0.le
    have hY : (1 - 1 / 2 ^ 42) * |Y| ≤ 2 ^ 53 * u := by
      rw [← ea] at hMu
      linarith only [hMu, t2, he]
    linarith only [he, hY, u0, hY0]
  have hround : ∀ Z : ℝ, |Z - M * u| < 2 ^ 12 * u → Model.roundAt F32.fmt Z =
      ((M / 2 ^ 29 + if M % 2 ^ 29 < 2 ^ 28 then 0 else 1 : ℕ) : ℝ) * 2 ^ K :=
    fun Z hZ => round_at hu hK hM1 hM2 hr hZ
  have main : Model.roundAt F32.fmt |F64.val y| = Model.roundAt F32.fmt |Y| := by
    rw [hround |F64.val y| (by rw [ea, sub_self, abs_zero]; positivity), hround |Y| (by
      rw [← ea, abs_sub_comm]
      exact (abs_abs_sub_abs_le _ _).trans_lt herr)]
  have hy0 : 0 < |F64.val y| := lt_of_lt_of_le (zpow_pos (by norm_num) _) al
  have hsm : |F64.val y - Y| < |F64.val y| := by
    refine herr.trans_le ?_
    rw [ea]
    have h52 : (2 : ℝ) ^ 52 ≤ M := by exact_mod_cast hM1
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h52) u0.le
  rcases le_or_gt 0 (F64.val y) with h | h
  · rw [abs_of_nonneg h] at hsm main
    have hY : 0 ≤ Y := by linarith only [(abs_lt.1 hsm).2]
    rwa [abs_of_nonneg hY] at main
  · rw [abs_of_neg h] at hsm main
    have hY : Y < 0 := by linarith only [(abs_lt.1 hsm).1]
    rw [abs_of_neg hY, Model.roundAt_neg, Model.roundAt_neg,
      Model.IEEERoundingMode.negate_nearest] at main
    exact neg_inj.1 main

end Mathri.Special.Cot
