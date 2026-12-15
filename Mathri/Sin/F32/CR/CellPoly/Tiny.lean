/-
The tiny inputs `0 < |x| < 2^-12` of the CellPoly `sinf` and `cosf`: the program returns the
rounding of a binary64 in the cell of the 25-bit grid that holds `sin x` (just below `|x|`) or
`cos x` (`(1 - 2^-25, 1)`).

* sin: `|x|(1 - 2^-25) < |sin x| < |x|`, and `x(1 - 2^-28)` (exact) lies between;
* cos: `1 - 2^-25 < cos x < 1`, and `1 - 2^-27`.
-/
module

public import Mathri.F32.CellNeg
public import Mathri.F32.CellPoly
public import Mathri.Sin.F32.CR.CellPoly.Fn
import Mathri.F32.CellReal
import Mathri.F64.Mode
import Mathri.F64.Ops
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The cell below a binary32 -/

/-- `|x| = N·2^K` on the scale of a cell of the 25-bit grid. -/
theorem scp_scale {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ (N : ℕ) (K : ℤ), -150 ≤ K ∧ 2 ≤ N ∧ N < 2 ^ 25 ∧ (K = -150 ∨ 2 ^ 24 ≤ N) ∧
      |F32.val x| = (N : ℝ) * 2 ^ K := by
  have hw := F32.bits32_lt x
  set w := ExecFloat.Binary.toNatBits x with hwdef
  have hs : |(if w / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  by_cases he : w / 2 ^ 23 % 256 = 0
  · have hv := F32.val_of_word_sub x he
    rw [← hwdef] at hv
    have hf : w % 2 ^ 23 ≠ 0 := by
      intro hf; rw [hv, hf] at h0; simp at h0
    refine ⟨2 * (w % 2 ^ 23), -150, le_rfl, by omega, by omega, Or.inl rfl, ?_⟩
    rw [hv, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by positivity),
      abs_of_pos (by positivity)]
    push_cast
    rw [show (-150 : ℤ) = -149 - 1 by norm_num, zpow_sub₀ (by norm_num), zpow_one]; ring
  · have hv := F32.val_of_word x hx he
    rw [← hwdef] at hv
    have hE : w / 2 ^ 23 % 256 < 256 := Nat.mod_lt _ (by norm_num)
    refine ⟨2 * (2 ^ 23 + w % 2 ^ 23), ((w / 2 ^ 23 % 256 : ℕ) : ℤ) - 151, by omega, by omega,
      by omega, Or.inr (by omega), ?_⟩
    rw [hv, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by positivity),
      abs_of_pos (by positivity)]
    generalize ((w / 2 ^ 23 % 256 : ℕ) : ℤ) = E
    generalize w % 2 ^ 23 = f
    rw [show E - 150 = E - 151 + 1 by ring, zpow_add₀ (by norm_num), zpow_one]
    push_cast
    ring

/-- A nonzero binary32 is at least `2^-149` in magnitude. -/
theorem scp_abs_ge {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
  obtain ⟨N, K, hK, hN2, -, -, hx'⟩ := scp_scale hx h0
  rw [hx']
  have h1 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
    rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have h2 : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ K := zpow_le_zpow_right₀ (by norm_num) hK
  have h3 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  rw [h1]
  exact mul_le_mul h3 h2 (by positivity) (by positivity)

/-- The cell of the 25-bit grid below a nonzero binary32 `|x|`. -/
theorem scp_cell_down {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ n : ℕ, F32.g25 n ≤ |F32.val x| * (1 - 1 / 2 ^ 25) ∧ F32.g25 (n + 1) = |F32.val x| := by
  obtain ⟨N, K, hK, hN2, hN, hNK, hx'⟩ := scp_scale hx h0
  have hk := two_zpow_pos K
  by_cases hc : K = -150 ∨ 2 ^ 24 ≤ N - 1
  · obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK (N := N - 1) (by omega) hc
    refine ⟨F32.cellIdx K (N - 1), ?_, ?_⟩
    · rw [g1, hx']
      have : (N : ℝ) < 2 ^ 25 := by exact_mod_cast hN
      have e : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [e]
      nlinarith only [this, hk]
    · rw [g2, hx']
      have e : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub (by omega)]; simp
      rw [e]
  · have hN24 : N = 2 ^ 24 := by omega
    have hK' : -150 ≤ K - 1 := by omega
    obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK' (N := 2 ^ 25 - 1) (by norm_num) (Or.inr (by norm_num))
    refine ⟨F32.cellIdx (K - 1) (2 ^ 25 - 1), ?_, ?_⟩
    · rw [g1, hx', hN24, zpow_sub₀ (by norm_num), zpow_one]
      push_cast
      have : (0 : ℝ) ≤ 2 ^ K := hk.le
      nlinarith only [this]
    · rw [g2, hx', hN24, zpow_sub₀ (by norm_num), zpow_one]
      push_cast
      ring

/-! ## The real functions near 0 -/

/-- `a(1 - 2^-25) < sin a < a` for `0 < a < 2^-12`. -/
theorem scp_sin_tiny {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 12) :
    a * (1 - 1 / 2 ^ 25) < Real.sin a ∧ Real.sin a < a := by
  refine ⟨?_, Real.sin_lt h0⟩
  have h2 := Real.sin_gt_sub_cube h0
  have ha2 : a ^ 2 < 1 / 2 ^ 24 := by
    have := mul_lt_mul'' h1 h1 h0.le h0.le; nlinarith only [this]
  have : a ^ 3 = a * a ^ 2 := by ring
  have h3 : a ^ 3 < a * (1 / 2 ^ 24) := by rw [this]; exact mul_lt_mul_of_pos_left ha2 h0
  linarith only [h2, h3, h0]

/-- `1 - 2^-25 < cos a < 1` for `0 < |a| < 2^-12`. -/
theorem scp_cos_tiny {a : ℝ} (h0 : a ≠ 0) (h1 : |a| < 1 / 2 ^ 12) :
    1 - 1 / 2 ^ 25 < Real.cos a ∧ Real.cos a < 1 := by
  have ha : 0 < |a| := abs_pos.2 h0
  have ha2 : a ^ 2 < 1 / 2 ^ 24 := by
    have := mul_lt_mul'' h1 h1 ha.le ha.le
    rw [← sq, sq_abs] at this; linarith only [this]
  have hp : 0 < a ^ 2 := by positivity
  have hpi := Real.pi_gt_three
  have hc := Real.cos_le_one_sub_mul_cos_sq (x := a) (by linarith only [h1, hpi])
  have hpi4 := Real.pi_lt_four
  have hk : 0 < 2 / Real.pi ^ 2 * a ^ 2 := by positivity
  exact ⟨by linarith only [Real.one_sub_sq_div_two_lt_cos h0, ha2], by linarith only [hc, hk]⟩

/-! ## The program -/

theorem scpWTiny : Fin64 (f64w wcpTinyMul) ∧ val (f64w wcpTinyMul) = 1 - 1 / 2 ^ 28 := by
  have := of_decodes (w := wcpTinyMul) (q := 1 - 1 / 2 ^ 28) (by decide +kernel); simpa using this

theorem scpWCos : Fin64 (f64w wcpCosTiny) ∧ val (f64w wcpCosTiny) = 1 - 1 / 2 ^ 27 := by
  have := of_decodes (w := wcpCosTiny) (q := 1 - 1 / 2 ^ 27) (by decide +kernel); simpa using this

/-- `x·(1 - 2^-28)` is exact. -/
private theorem scp_mul_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hsmall : |F32.val x| < 1) :
    Fin64 (ExecFloat.Binary.mul (extM m x) (f64w wcpTinyMul) m) ∧
      val (ExecFloat.Binary.mul (extM m x) (f64w wcpTinyMul) m) = F32.val x * (1 - 1 / 2 ^ 28) := by
  obtain ⟨hc, hcv⟩ := scpWTiny
  obtain ⟨hef, hev⟩ := extM_spec m hx
  rw [← hev, ← hcv]
  refine mulM_exact m hef hc ?_ ?_
  · rw [hev, hcv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 28)]
    have : |F32.val x| * (1 - 1 / 2 ^ 28) ≤ 1 :=
      (mul_le_mul hsmall.le (by norm_num : (1 - 1 / 2 ^ 28 : ℝ) ≤ 1) (by norm_num)
        (by norm_num)).trans (by norm_num)
    exact this.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_num]; norm_num)
  · obtain ⟨M, e, hMe, hM, he⟩ := F32.onGrid_val hx
    rw [hev, hcv, hMe]
    refine ⟨M * (2 ^ 28 - 1), e - 28, ?_, ?_, by omega⟩
    · push_cast; rw [zpow_sub₀ (by norm_num)]; ring
    · rw [abs_mul]
      calc |M| * |(2 ^ 28 - 1 : ℤ)| ≤ (2 ^ 24 - 1) * (2 ^ 28 - 1) :=
            mul_le_mul (by omega) (by norm_num) (abs_nonneg _) (by norm_num)
        _ < 2 ^ 53 := by norm_num

private theorem maxR_ge : (1 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **sinf**, `0 < |x| < 2^-12`. -/
theorem scpTiny_sin (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.sin (F32.val x))
      (rndM m (ExecFloat.Binary.mul (extM m x) (f64w wcpTinyMul) m)) := by
  obtain ⟨yf, yv⟩ := scp_mul_exact m hx (by linarith only [h1])
  obtain ⟨n, g1, g2⟩ := scp_cell_down hx h0
  have ha : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨s1, s2⟩ := scp_sin_tiny ha h1
  have hp : 0 < Real.sin |F32.val x| := by
    have : 0 < |F32.val x| * (1 - 1 / 2 ^ 25) := mul_pos ha (by norm_num)
    linarith only [this, s1]
  have hS : |Real.sin (F32.val x)| = Real.sin |F32.val x| := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h] at hp ⊢; exact abs_of_pos hp
    · rw [abs_of_neg h] at hp ⊢; rw [Real.sin_neg] at hp ⊢; exact abs_of_neg (by linarith only [hp])
  have hy : |val (ExecFloat.Binary.mul (extM m x) (f64w wcpTinyMul) m)| =
      |F32.val x| * (1 - 1 / 2 ^ 28) := by
    rw [yv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 28)]
  have hsg : Real.sin (F32.val x) < 0 ↔ F32.val x < 0 := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h] at hp
      exact ⟨fun h' => absurd h' (not_lt.2 hp.le), fun h' => absurd h' (not_lt.2 h)⟩
    · rw [abs_of_neg h, Real.sin_neg] at hp
      exact ⟨fun _ => h, fun _ => by linarith only [hp]⟩
  refine F32.isRound_of_cell_signed m n yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [yv]; exact mul_ne_zero h0 (by norm_num)
  · rw [yv, hsg]
    constructor
    · intro h; by_contra hc; push Not at hc
      have : 0 ≤ F32.val x * (1 - 1 / 2 ^ 28) := mul_nonneg hc (by norm_num)
      linarith only [this, h]
    · intro h; exact mul_neg_of_neg_of_pos h (by norm_num)
  · rw [hy]
    have : |F32.val x| * (1 - 1 / 2 ^ 28) ≤ 1 :=
      (mul_le_mul h1.le (show (1 - 1 / 2 ^ 28 : ℝ) ≤ 1 by norm_num) (by norm_num)
        (by norm_num)).trans (by norm_num)
    exact this.trans maxR_ge
  · rw [hy]; nlinarith only [ha, g1]
  · rw [hy, g2]; nlinarith only [ha]
  · rw [hS]; linarith only [s1, g1]
  · rw [hS, g2]; exact s2

/-- **cosf**, `0 < |x| < 2^-12`. -/
theorem scpTiny_cos (m : Mode) {x : Binary32} (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.cos (F32.val x)) (rndM m (f64w wcpCosTiny)) := by
  obtain ⟨cf, cv⟩ := scpWCos
  have g : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 ∧ F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by
    unfold F32.g25; norm_num
  obtain ⟨s1, s2⟩ := scp_cos_tiny h0 h1
  refine isRound_of_cell m cf ?_ (n := 127 * 2 ^ 24 - 1) ?_ ?_ ?_ ?_
  · rw [cv]; exact le_trans (by norm_num) maxR_ge
  · rw [cv, g.1]; norm_num
  · rw [cv, g.2]; norm_num
  · rw [g.1]; exact s1
  · rw [g.2]; exact s2

end Mathri.Sin
