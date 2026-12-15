/-
The tiny inputs `0 < |x| < 2^-12` of the CellPoly `asinhf` and `atanhf`: the program returns the
rounding of the exact `x·(1 - 2^-27)` (asinh) or `x·(1 + 2^-26)` (atanh), which lies in the cell of the 25-bit grid next to `|x|`
that holds `|F(x)|`:

* asinh: `|x|(1 - 2^-25) < |x| - |x|³/2 ≤ arsinh |x| < |x|` (`Mathri.Real.arsinh_tiny`);
* atanh: `|x| < artanh |x| ≤ |x| + |x|³/2 < |x|(1 + 2^-25)` (`Mathri.Real.artanh_tiny`).

The cells next to `|x|` (`cp_cell_up`, `cp_cell_down`) are copied from
`Mathri.Sinh.F32.CR.CellPoly.Tiny`.
-/
module

public import Mathri.F32.CellNeg
public import Mathri.F32.CellPoly
public import Mathri.Asinh.F32.CR.CellPoly.Fn
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathri.Asinh.Spec
import Mathri.F32.Bits
import Mathri.F32.CellReal
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Ops
import Mathri.Real.HypTiny

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-! ## The cells next to a binary32 -/

/-- `|x| = N·2^K` on the scale of a cell of the 25-bit grid. -/
private theorem cp_scale {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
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
private theorem cp_cell_up {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ n : ℕ, F32.g25 n = |F32.val x| ∧ |F32.val x| * (1 + 1 / 2 ^ 25) < F32.g25 (n + 1) := by
  obtain ⟨N, K, hK, hN2, hN, hNK, hx'⟩ := cp_scale hx h0
  obtain ⟨g1, g2⟩ := F32.g25_cellIdx hK hN hNK
  refine ⟨F32.cellIdx K N, by rw [g1, hx'], ?_⟩
  rw [g2, hx']
  have hk := two_zpow_pos K
  have : (N : ℝ) < 2 ^ 25 := by exact_mod_cast hN
  nlinarith only [this, hk]

/-- The cell of the 25-bit grid below a nonzero binary32 `|x|`. -/
private theorem cp_cell_down {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    ∃ n : ℕ, F32.g25 n ≤ |F32.val x| * (1 - 1 / 2 ^ 25) ∧ F32.g25 (n + 1) = |F32.val x| := by
  obtain ⟨N, K, hK, hN2, hN, hNK, hx'⟩ := cp_scale hx h0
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

/-! ## The tiny paths -/

theorem cpWTinyAs : Fin64 (f64w wTinyAs) ∧ val (f64w wTinyAs) = 1 - 1 / 2 ^ 27 := by
  have := of_decodes (w := wTinyAs) (q := 1 - 1 / 2 ^ 27) (by decide +kernel); simpa using this

theorem cpWTinyAt : Fin64 (f64w wTinyAt) ∧ val (f64w wTinyAt) = 1 + 1 / 2 ^ 26 := by
  have := of_decodes (w := wTinyAt) (q := 1 + 1 / 2 ^ 26) (by decide +kernel); simpa using this

/-- `x·C·2^-27` is exact for `|C| ≤ 2^27 + 2`. -/
private theorem cp_mul_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {c : Binary64} {C : ℤ}
    (hc : Fin64 c) (hcv : val c = (C : ℝ) * 2 ^ (-27 : ℤ)) (hC : |C| ≤ 2 ^ 27 + 2)
    (hsmall : |F32.val x| < 1) :
    Fin64 (mul64M m (extM m x) c) ∧ val (mul64M m (extM m x) c) = F32.val x * val c := by
  obtain ⟨hef, hev⟩ := extM_spec m hx
  rw [← hev]
  refine mulM_exact m hef hc ?_ ?_
  · rw [hev, hcv, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
    have h1 : |(C : ℝ)| ≤ 2 ^ 27 + 2 := by exact_mod_cast hC
    have h2 : (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 ^ 27 := by norm_num
    rw [h2]
    have : |F32.val x| * (|(C : ℝ)| * (1 / 2 ^ 27)) ≤ 1 * ((2 ^ 27 + 2) * (1 / 2 ^ 27)) :=
      mul_le_mul hsmall.le (mul_le_mul_of_nonneg_right h1 (by norm_num)) (by positivity)
        (by norm_num)
    exact this.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_num]; norm_num)
  · obtain ⟨M, e, hMe, hM, he⟩ := F32.onGrid_val hx
    rw [hev, hcv, hMe]
    refine ⟨M * C, e - 27, ?_, ?_, by omega⟩
    · push_cast; rw [zpow_sub₀ (by norm_num)]; rw [zpow_neg]; ring
    · rw [abs_mul]
      calc |M| * |C| ≤ (2 ^ 24 - 1) * (2 ^ 27 + 2) :=
            mul_le_mul (by omega) hC (abs_nonneg _) (by norm_num)
        _ < 2 ^ 53 := by norm_num

private theorem maxR_ge : (1 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- An odd `F` with `|F(x)|` and `|x|·c` in one cell, `c` close to `1`, rounds like `x·c`. -/
private theorem cp_tiny_odd (m : Mode) {x : Binary32} (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) {c : Binary64} {cv : ℝ} (hcv : val c = cv)
    (hc0 : 0 < cv) (hc1 : cv ≤ 2) (hy : Fin64 (mul64M m (extM m x) c))
    (yv : val (mul64M m (extM m x) c) = F32.val x * val c) {v : ℝ} (hsg : v < 0 ↔ F32.val x < 0)
    {n : ℕ} (g1 : F32.g25 n < |F32.val x| * cv) (g2 : |F32.val x| * cv < F32.g25 (n + 1))
    (s1 : F32.g25 n < |v|) (s2 : |v| < F32.g25 (n + 1)) :
    F32.IsRound m v (rndM m (mul64M m (extM m x) c)) := by
  have hya : |val (mul64M m (extM m x) c)| = |F32.val x| * cv := by
    rw [yv, hcv, abs_mul, abs_of_pos hc0]
  refine F32.isRound_of_cell_signed m n hy ?_ ?_ ?_ (by rw [hya]; exact g1) (by rw [hya]; exact g2)
    s1 s2
  · rw [yv, hcv]; exact mul_ne_zero h0 hc0.ne'
  · rw [yv, hcv, hsg]
    constructor
    · intro h; by_contra hc; push Not at hc
      have : 0 ≤ F32.val x * cv := mul_nonneg hc hc0.le
      linarith only [this, h]
    · intro h; exact mul_neg_of_neg_of_pos h hc0
  · rw [hya]
    have : |F32.val x| * cv ≤ 1 := by
      have := mul_le_mul h1.le hc1 hc0.le (by norm_num)
      linarith only [this]
    exact this.trans maxR_ge

/-- **asinh**, `0 < |x| < 2^-12`. -/
theorem cpTiny_asinh (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.arsinh (F32.val x)) (rndM m (mul64M m (extM m x) (f64w wTinyAs))) := by
  obtain ⟨cf, cv⟩ := cpWTinyAs
  obtain ⟨yf, yv⟩ := cp_mul_exact m hx cf (C := 2 ^ 27 - 1) (by rw [cv]; norm_num) (by norm_num)
    (by linarith only [h1])
  obtain ⟨n, g1, g2⟩ := cp_cell_down hx h0
  have ha : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨s1, s2⟩ := Mathri.Real.arsinh_tiny ha (by linarith only [h1])
  have hS : |Real.arsinh (F32.val x)| = Real.arsinh |F32.val x| := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arsinh_nonneg_iff.2 h)]
    · rw [abs_of_neg h, Real.arsinh_neg, abs_of_neg (Real.arsinh_neg_iff.2 h)]
  have h3 : |F32.val x| ^ 3 / 2 < |F32.val x| * (1 / 2 ^ 25) := by
    have ha2 : |F32.val x| ^ 2 < 1 / 2 ^ 24 := by
      have := mul_lt_mul'' h1 h1 ha.le ha.le; nlinarith only [this]
    have e : |F32.val x| ^ 3 = |F32.val x| * |F32.val x| ^ 2 := by ring
    rw [e]; nlinarith only [mul_lt_mul_of_pos_left ha2 ha]
  refine cp_tiny_odd m h0 h1 cv (by norm_num) (by norm_num) yf yv Real.arsinh_neg_iff (n := n) ?_ ?_
    ?_ ?_
  · nlinarith only [ha, g1]
  · rw [g2]; nlinarith only [ha]
  · rw [hS]; linarith only [s1, g1, h3]
  · rw [hS, g2]; exact s2

/-- **atanh**, `0 < |x| < 2^-12`. -/
theorem cpTiny_atanh (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 12) :
    F32.IsRound m (Real.artanh (F32.val x)) (rndM m (mul64M m (extM m x) (f64w wTinyAt))) := by
  obtain ⟨cf, cv⟩ := cpWTinyAt
  obtain ⟨yf, yv⟩ := cp_mul_exact m hx cf (C := 2 ^ 27 + 2) (by rw [cv]; norm_num) (by norm_num)
    (by linarith only [h1])
  obtain ⟨n, g1, g2⟩ := cp_cell_up hx h0
  have ha : 0 < |F32.val x| := abs_pos.2 h0
  obtain ⟨s1, s2⟩ := Mathri.Real.artanh_tiny ha (by linarith only [h1])
  have hodd := Mathri.Asinh.artanh_odd
  have hlt : |F32.val x| < 1 := by linarith only [h1]
  have hS : |Real.artanh (F32.val x)| = Real.artanh |F32.val x| := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.artanh_nonneg h)]
    · have hp : 0 < Real.artanh (-F32.val x) :=
        Real.artanh_pos ⟨by linarith only [h], by rw [abs_of_neg h] at hlt; exact hlt⟩
      rw [hodd] at hp
      rw [abs_of_neg h, hodd, abs_of_neg (by linarith only [hp])]
  have hsg : Real.artanh (F32.val x) < 0 ↔ F32.val x < 0 := by
    constructor
    · intro h; by_contra hc; push Not at hc
      have := Real.artanh_nonneg hc; linarith only [this, h]
    · intro h
      have hp : 0 < Real.artanh (-F32.val x) :=
        Real.artanh_pos ⟨by linarith only [h], by rw [abs_of_neg h] at hlt; exact hlt⟩
      rw [hodd] at hp; linarith only [hp]
  have h3 : |F32.val x| ^ 3 / 2 < |F32.val x| * (1 / 2 ^ 25) := by
    have ha2 : |F32.val x| ^ 2 < 1 / 2 ^ 24 := by
      have := mul_lt_mul'' h1 h1 ha.le ha.le; nlinarith only [this]
    have e : |F32.val x| ^ 3 = |F32.val x| * |F32.val x| ^ 2 := by ring
    rw [e]; nlinarith only [mul_lt_mul_of_pos_left ha2 ha]
  refine cp_tiny_odd m h0 h1 cv (by norm_num) (by norm_num) yf yv hsg (n := n) ?_ ?_ ?_ ?_
  · rw [g1]; nlinarith only [ha]
  · nlinarith only [ha, g2]
  · rw [hS, g1]; exact s1
  · rw [hS]; linarith only [s2, g2, h3]

end Mathri.Asinh
