/-
The tiny inputs `0 < |x| < 2^-12` of the CellPoly `sinhf`, `coshf` and `tanhf`: the program
returns the rounding of a binary64 that lies in the cell of the 25-bit grid next to `|x|` (or `1`)
that holds `|F(x)|`.

* sinh: `x < sinh x < x(1 + 2^-25)` for `x > 0`, and `x(1 + 2^-28)` (exact) lies between too;
* tanh: `x(1 - 2^-25) < tanh x < x`, and `x(1 - 2^-28)`;
* cosh: `1 < cosh x < 1 + 2^-24`, and `1 + 2^-28`.

The cells: `|x|` is a point of the 25-bit grid, its neighbours are within `2^-25·|x|`
(`hcp_cell_up`, `hcp_cell_down`).
-/
module

public import Mathri.F32.CellNeg
public import Mathri.F32.CellPoly
public import Mathri.Sinh.F32.CR.CellPoly.Fn
import Mathri.F32.Bits
import Mathri.F32.CellReal
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Finset

set_option exponentiation.threshold 2000

/-! ## The cells next to a binary32 -/

/-- `|x| = N·2^K` on the scale of a cell of the 25-bit grid. -/
private theorem hcp_scale {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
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

/-- The cell of the 25-bit grid above a nonzero binary32 `|x|`. -/
theorem hcp_cell_up {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ n : ℕ, F32.g25 n = |F32.val x| ∧ |F32.val x| * (1 + 1 / 2 ^ 25) < F32.g25 (n + 1) := by
  obtain ⟨N, K, hK, hN2, hN, hNK, hx'⟩ := hcp_scale hx h0
  obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK hN hNK
  refine ⟨F32.cellIdx K N, by rw [g1, hx'], ?_⟩
  rw [g2, hx']
  have hk := two_zpow_pos K
  have : (N : ℝ) < 2 ^ 25 := by exact_mod_cast hN
  nlinarith only [this, hk]

/-- The cell of the 25-bit grid below a nonzero binary32 `|x|`. -/
theorem hcp_cell_down {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ n : ℕ, F32.g25 n ≤ |F32.val x| * (1 - 1 / 2 ^ 25) ∧ F32.g25 (n + 1) = |F32.val x| := by
  obtain ⟨N, K, hK, hN2, hN, hNK, hx'⟩ := hcp_scale hx h0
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

private theorem exp4 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |Real.exp a - (1 + a + a ^ 2 / 2 + a ^ 3 / 6)| ≤ 5 / 96 * a ^ 4 ∧
      |Real.exp (-a) - (1 - a + a ^ 2 / 2 - a ^ 3 / 6)| ≤ 5 / 96 * a ^ 4 := by
  have e1 := Real.exp_bound (x := a) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  have e2 := Real.exp_bound (x := -a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 4)
    (by norm_num)
  have s1 : ∑ i ∈ range 4, a ^ i / (i.factorial : ℝ) = 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  have s2 : ∑ i ∈ range 4, (-a) ^ i / (i.factorial : ℝ) = 1 - a + a ^ 2 / 2 - a ^ 3 / 6 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s1] at e1
  rw [s2, abs_neg] at e2
  rw [abs_of_nonneg h0] at e1 e2
  refine ⟨e1.trans (le_of_eq ?_), e2.trans (le_of_eq ?_)⟩ <;>
  · simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast; ring

/-- `a < sinh a < a(1 + 2^-25)`. -/
theorem hcp_sinh_tiny {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 12) :
    a < Real.sinh a ∧ Real.sinh a < a * (1 + 1 / 2 ^ 25) := by
  have h := abs_le.1 (Mathri.Real.sinh_taylor9 h0.le (by linarith only [h1]))
  have ha2 : a ^ 2 < 1 / 2 ^ 24 := by
    have := mul_lt_mul'' h1 h1 h0.le h0.le; nlinarith only [this]
  have p3 : 0 < a ^ 3 := by positivity
  have hb : a ^ 2 ≤ 1 := by linarith only [ha2]
  have q5 : a ^ 5 ≤ a ^ 3 := by nlinarith only [p3, hb, sq_nonneg a]
  have q7 : a ^ 7 ≤ a ^ 3 := by
    have : a ^ 7 = a ^ 5 * a ^ 2 := by ring
    have : 0 ≤ a ^ 5 := by positivity
    nlinarith only [this, hb, q5, ‹a ^ 7 = a ^ 5 * a ^ 2›]
  have q9 : a ^ 9 ≤ a ^ 3 := by
    have e : a ^ 9 = a ^ 7 * a ^ 2 := by ring
    have : 0 ≤ a ^ 7 := by positivity
    nlinarith only [this, hb, q7, e]
  have q11 : a ^ 11 ≤ a ^ 3 := by
    have e : a ^ 11 = a ^ 9 * a ^ 2 := by ring
    have : 0 ≤ a ^ 9 := by positivity
    nlinarith only [this, hb, q9, e]
  have p5 : 0 ≤ a ^ 5 := by positivity
  have p7 : 0 ≤ a ^ 7 := by positivity
  have p9 : 0 ≤ a ^ 9 := by positivity
  have e3 : a ^ 3 = a * a ^ 2 := by ring
  have h3 : a ^ 3 < a * (1 / 2 ^ 24) := by rw [e3]; exact mul_lt_mul_of_pos_left ha2 h0
  constructor
  · linarith only [h.1, p3, q11, p5, p7, p9]
  · linarith only [h.2, q5, q7, q9, q11, h3, p3]

/-- `a(1 - 2^-25) < tanh a < a`. -/
theorem hcp_tanh_tiny {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / 2 ^ 12) :
    a * (1 - 1 / 2 ^ 25) < Real.tanh a ∧ Real.tanh a < a := by
  obtain ⟨e1, e2⟩ := exp4 h0.le (by linarith only [h1])
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  have hp := Real.exp_pos a
  have hn := Real.exp_pos (-a)
  have hd : 0 < Real.exp a + Real.exp (-a) := by linarith only [hp, hn]
  have ha2 : a ^ 2 < 1 / 2 ^ 24 := by
    have := mul_lt_mul'' h1 h1 h0.le h0.le; nlinarith only [this]
  have p3 : 0 < a ^ 3 := by positivity
  have p4 : 0 ≤ a ^ 4 := by positivity
  have p5 : 0 ≤ a ^ 5 := by positivity
  have q4 : a ^ 4 ≤ a ^ 3 * (1 / 2 ^ 12) := by
    have : a ^ 4 = a ^ 3 * a := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h1.le p3.le
  have q5 : a ^ 5 ≤ a ^ 3 * (1 / 2 ^ 24) := by
    have : a ^ 5 = a ^ 3 * a ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left ha2.le p3.le
  have e3 : a ^ 3 = a * a ^ 2 := by ring
  have h3 : a ^ 3 < a * (1 / 2 ^ 24) := by rw [e3]; exact mul_lt_mul_of_pos_left ha2 h0
  rw [Real.tanh_eq]
  constructor
  · rw [lt_div_iff₀ hd]
    -- a(1 - 2^-25)(e^a + e^-a) < e^a - e^-a
    have k1 : a * (Real.exp a + Real.exp (-a)) ≤ a * (2 + a ^ 2 + 5 / 48 * a ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ h0.le; linarith only [r1, r2]
    have k2 : 2 * a + a ^ 3 / 3 - 5 / 48 * a ^ 4 ≤ Real.exp a - Real.exp (-a) := by
      linarith only [l1, r2]
    have k4 : a * (1 / 2 ^ 25) * 2 ≤ a * (1 / 2 ^ 25) * (Real.exp a + Real.exp (-a)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := Real.add_one_le_exp a
      have := Real.add_one_le_exp (-a)
      linarith
    nlinarith only [k1, k2, k4, h3, q4, q5, p3, h0, h1]
  · rw [div_lt_iff₀ hd]
    have k1 : a * (2 + a ^ 2 - 5 / 48 * a ^ 4) ≤ a * (Real.exp a + Real.exp (-a)) := by
      apply mul_le_mul_of_nonneg_left _ h0.le; linarith only [l1, l2]
    have k2 : Real.exp a - Real.exp (-a) ≤ 2 * a + a ^ 3 / 3 + 5 / 48 * a ^ 4 := by
      linarith only [r1, l2]
    nlinarith only [k1, k2, q4, q5, p3, h0]

/-- `1 < cosh a < 1 + 2^-24` for `0 < |a| < 2^-12`. -/
theorem hcp_cosh_tiny {a : ℝ} (h0 : a ≠ 0) (h1 : |a| < 1 / 2 ^ 12) :
    1 < Real.cosh a ∧ Real.cosh a < 1 + 1 / 2 ^ 24 := by
  refine ⟨Real.one_lt_cosh.2 h0, ?_⟩
  rw [← Real.cosh_abs]
  set b := |a|
  have hb0 : 0 ≤ b := abs_nonneg a
  obtain ⟨e1, e2⟩ := exp4 hb0 (by linarith only [h1])
  have r1 := (abs_le.1 e1).2
  have r2 := (abs_le.1 e2).2
  have hb2 : b ^ 2 < 1 / 2 ^ 24 := by
    have := mul_le_mul h1.le h1.le hb0 (by norm_num); nlinarith only [this, h1, hb0]
  have p4 : b ^ 4 ≤ b ^ 2 := by
    have : b ^ 4 = b ^ 2 * b ^ 2 := by ring
    have hp : 0 ≤ b ^ 2 := sq_nonneg b
    rw [this]; nlinarith only [hp, hb2]
  rw [Real.cosh_eq]
  nlinarith only [r1, r2, hb2, p4]

/-! ## The tiny paths -/

theorem hcpWUp : Fin64 (f64w wHUp) ∧ val (f64w wHUp) = 1 + 1 / 2 ^ 28 := by
  have := of_decodes (w := wHUp) (q := 1 + 1 / 2 ^ 28) (by decide +kernel); simpa using this

theorem hcpWDn : Fin64 (f64w wHDn) ∧ val (f64w wHDn) = 1 - 1 / 2 ^ 28 := by
  have := of_decodes (w := wHDn) (q := 1 - 1 / 2 ^ 28) (by decide +kernel); simpa using this

/-- `x·(1 ± 2^-28)` is exact. -/
private theorem hcp_mul_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {c : Binary64} {C : ℤ}
    (hc : Fin64 c) (hcv : val c = (C : ℝ) * 2 ^ (-28 : ℤ)) (hC : |C| ≤ 2 ^ 28 + 1)
    (hsmall : |F32.val x| < 1) :
    Fin64 (mul64M m (extM m x) c) ∧ val (mul64M m (extM m x) c) = F32.val x * val c := by
  obtain ⟨hef, hev⟩ := extM_spec m hx
  rw [← hev]
  refine mulM_exact m hef hc ?_ ?_
  · rw [hev, hcv, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
    have h1 : |(C : ℝ)| ≤ 2 ^ 28 + 1 := by exact_mod_cast hC
    have h2 : (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 := by norm_num
    rw [h2]
    have : |F32.val x| * (|(C : ℝ)| * (1 / 2 ^ 28)) ≤ 1 * ((2 ^ 28 + 1) * (1 / 2 ^ 28)) :=
      mul_le_mul hsmall.le (mul_le_mul_of_nonneg_right h1 (by norm_num)) (by positivity)
        (by norm_num)
    exact this.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_num]; norm_num)
  · obtain ⟨M, e, hMe, hM, he⟩ := F32.onGrid_val hx
    rw [hev, hcv, hMe]
    refine ⟨M * C, e - 28, ?_, ?_, by omega⟩
    · push_cast; rw [zpow_sub₀ (by norm_num)]; rw [zpow_neg]; ring
    · rw [abs_mul]
      calc |M| * |C| ≤ (2 ^ 24 - 1) * (2 ^ 28 + 1) :=
            mul_le_mul (by omega) hC (abs_nonneg _) (by norm_num)
        _ < 2 ^ 53 := by norm_num

private theorem maxR_ge : (1 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **sinh**, `0 < |x| < 2^-12`. -/
theorem hcpTiny_sinh (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.sinh (F32.val x)) (rndM m (mul64M m (extM m x) (f64w wHUp))) := by
  obtain ⟨cf, cv⟩ := hcpWUp
  obtain ⟨yf, yv⟩ := hcp_mul_exact m hx cf (C := 2 ^ 28 + 1) (by rw [cv]; norm_num) (by norm_num)
    (by linarith only [h1])
  obtain ⟨n, g1, g2⟩ := hcp_cell_up hx h0
  have ha : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨s1, s2⟩ := hcp_sinh_tiny ha h1
  have hS : |Real.sinh (F32.val x)| = Real.sinh |F32.val x| := Real.abs_sinh _
  have hy : |val (mul64M m (extM m x) (f64w wHUp))| = |F32.val x| * (1 + 1 / 2 ^ 28) := by
    rw [yv, cv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 28)]
  refine F32.isRound_of_cell_signed m n yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [yv, cv]; exact mul_ne_zero h0 (by norm_num)
  · rw [yv, cv, Real.sinh_neg_iff]
    constructor
    · intro h; by_contra hc; push Not at hc
      have : 0 ≤ F32.val x * (1 + 1 / 2 ^ 28) := mul_nonneg hc (by norm_num)
      linarith only [this, h]
    · intro h; exact mul_neg_of_neg_of_pos h (by norm_num)
  · rw [hy]
    have : |F32.val x| * (1 + 1 / 2 ^ 28) ≤ 1 := by
      have := mul_le_mul h1.le (show (1 + 1 / 2 ^ 28 : ℝ) ≤ 2 by norm_num) (by norm_num)
        (by norm_num)
      linarith only [this]
    exact this.trans maxR_ge
  · rw [hy, g1]; nlinarith only [ha]
  · rw [hy]; nlinarith only [ha, g2]
  · rw [hS, g1]; exact s1
  · rw [hS]; linarith only [s2, g2]

/-- **tanh**, `0 < |x| < 2^-12`. -/
theorem hcpTiny_tanh (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.tanh (F32.val x)) (rndM m (mul64M m (extM m x) (f64w wHDn))) := by
  obtain ⟨cf, cv⟩ := hcpWDn
  obtain ⟨yf, yv⟩ := hcp_mul_exact m hx cf (C := 2 ^ 28 - 1) (by rw [cv]; norm_num) (by norm_num)
    (by linarith only [h1])
  obtain ⟨n, g1, g2⟩ := hcp_cell_down hx h0
  have ha : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨s1, s2⟩ := hcp_tanh_tiny ha h1
  have hT : |Real.tanh (F32.val x)| = Real.tanh |F32.val x| := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 h) (Real.cosh_pos _).le
    · rw [abs_of_neg h, Real.tanh_neg, abs_of_neg]
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 h) (Real.cosh_pos _)
  have hy : |val (mul64M m (extM m x) (f64w wHDn))| = |F32.val x| * (1 - 1 / 2 ^ 28) := by
    rw [yv, cv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 28)]
  have hsg : Real.tanh (F32.val x) < 0 ↔ F32.val x < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_lt.2 (Real.cosh_pos _).le)
      · exact Real.sinh_neg_iff.1 h
    · intro h; exact Or.inr ⟨Real.sinh_neg_iff.2 h, Real.cosh_pos _⟩
  refine F32.isRound_of_cell_signed m n yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [yv, cv]; exact mul_ne_zero h0 (by norm_num)
  · rw [yv, cv, hsg]
    constructor
    · intro h; by_contra hc; push Not at hc
      have : 0 ≤ F32.val x * (1 - 1 / 2 ^ 28) := mul_nonneg hc (by norm_num)
      linarith only [this, h]
    · intro h; exact mul_neg_of_neg_of_pos h (by norm_num)
  · rw [hy]
    have : |F32.val x| * (1 - 1 / 2 ^ 28) ≤ 1 := by
      have := mul_le_mul h1.le (show (1 - 1 / 2 ^ 28 : ℝ) ≤ 1 by norm_num) (by norm_num)
        (by norm_num)
      linarith only [this]
    exact this.trans maxR_ge
  · rw [hy]; nlinarith only [ha, g1]
  · rw [hy, g2]; nlinarith only [ha]
  · rw [hT]; linarith only [s1, g1]
  · rw [hT, g2]; exact s2

/-- The cell of `1`: `(1, 1 + 2^-24)`. -/
def hcpN1 : ℕ := 127 * 2 ^ 24

theorem hcpN1_g : F32.g25 hcpN1 = 1 ∧ F32.g25 (hcpN1 + 1) = 1 + 1 / 2 ^ 24 ∧
    F32.g25 (hcpN1 - 1) = 1 - 1 / 2 ^ 25 := by
  unfold F32.g25 hcpN1; norm_num

/-- **cosh**, `0 < |x| < 2^-12`. -/
theorem hcpTiny_cosh (m : Mode) {x : Binary32} (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.cosh (F32.val x)) (rndM m (f64w wHUp)) := by
  obtain ⟨cf, cv⟩ := hcpWUp
  obtain ⟨g1, g2, -⟩ := hcpN1_g
  obtain ⟨s1, s2⟩ := hcp_cosh_tiny h0 h1
  refine isRound_of_cell m cf ?_ (n := hcpN1) ?_ ?_ ?_ ?_
  · rw [cv]; refine le_trans ?_ (show (2 : ℝ) ≤ F32.maxR from ?_)
    · norm_num
    · rw [F32.maxR, F32.posMax_eq]; norm_num
  · rw [cv, g1]; norm_num
  · rw [cv, g2]; norm_num
  · rw [g1]; exact s1
  · rw [g2]; exact s2

end Mathri.Sinh
