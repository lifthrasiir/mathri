/-
The tiny inputs `0 < |x| < 2^-25` of the CellPoly `log1pf`: the program returns the rounding of
the exact `x·(1 - 2^-26)` for `x > 0` and `x·(1 + 2^-26)` for `x < 0`, which lies in the cell of
the 25-bit grid next to `|x|` that holds `|log(1 + x)|`:

* `x > 0`: `x(1 - 2^-25) < x - x²/2 - 2x⁴ ≤ log(1 + x) < x`;
* `x < 0`, `a = -x`: `a < -log(1 - a) ≤ a + a²/2 + a³/3 + 2a⁴ < a(1 + 2^-25)`.

The cells next to `|x|`, the exact product and the rounding (`cp_cell_up`, `cp_cell_down`,
`cp_mul_exact`, `cp_tiny_odd`) are copies of the private lemmas of
`Mathri.Asinh.F32.CR.CellPoly.Tiny`.
-/
module

public import Mathri.Log1p.F32.CR.Fn
public import Mathri.F32.CellNeg
public import Mathri.F32.CellPoly
import Mathri.Asinh.F32.CR.CellPoly.Tiny
import Mathri.Log1p.Real
import Mathri.F32.Bits
import Mathri.F32.CellReal
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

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


theorem lpWTp : Fin64 (f64w wTp) ∧ val (f64w wTp) = 1 - 1 / 2 ^ 26 := by
  have := of_decodes (w := wTp) (q := 1 - 1 / 2 ^ 26) (by decide +kernel); simpa using this

/-- **`0 < x < 2^-25`.** -/
theorem lpTiny_pos (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (h1 : |F32.val x| < 1 / 2 ^ 25) :
    F32.IsRound m (Real.log (1 + F32.val x)) (rndM m (mul64M m (extM m x) (f64w wTp))) := by
  obtain ⟨cf, cv⟩ := lpWTp
  obtain ⟨yf, yv⟩ := cp_mul_exact m hx cf (C := 2 ^ 27 - 2) (by rw [cv]; norm_num) (by norm_num)
    (by linarith only [h1])
  have h0 : F32.val x ≠ 0 := hp.ne'
  obtain ⟨n, g1, g2⟩ := cp_cell_down hx h0
  rw [abs_of_pos hp] at g1 g2 h1
  set a := F32.val x
  have hs := log1p_ser (x := a) (by rw [abs_of_pos hp]; linarith only [h1])
  rw [abs_of_pos hp] at hs
  have hlt : Real.log (1 + a) < a := by
    have := Real.log_lt_sub_one_of_pos (by linarith only [hp] : (0 : ℝ) < 1 + a)
      (by linarith only [hp]); linarith only [this]
  have hpos : 0 < Real.log (1 + a) := Real.log_pos (by linarith only [hp])
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 25) := by rw [sq]; exact mul_le_mul_of_nonneg_left h1.le hp.le
  have ha3 : 0 ≤ a ^ 3 := by positivity
  have ha4 : a ^ 4 ≤ a * (1 / 2 ^ 75) := by
    have : a ^ 3 ≤ (1 / 2 ^ 25) ^ 3 := pow_le_pow_left₀ hp.le h1.le 3
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) hp.le
  have hlo : a * (1 - 1 / 2 ^ 25) < Real.log (1 + a) := by
    have := (abs_le.1 hs).1; nlinarith only [this, ha2, ha3, ha4, hp]
  refine cp_tiny_odd m h0 (by rw [abs_of_pos hp]; linarith only [h1]) cv (by norm_num) (by norm_num)
    yf yv (v := Real.log (1 + a)) ⟨fun h => by linarith only [h, hpos], fun h => by
      linarith only [h, hp]⟩ (n := n) ?_ ?_ ?_ ?_
  · rw [abs_of_pos hp]; nlinarith only [g1, hp]
  · rw [abs_of_pos hp, g2]; nlinarith only [hp]
  · rw [abs_of_pos hpos]; linarith only [g1, hlo]
  · rw [abs_of_pos hpos, g2]; exact hlt

/-- **`-2^-25 < x < 0`.** -/
theorem lpTiny_neg (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hn : F32.val x < 0)
    (h1 : |F32.val x| < 1 / 2 ^ 25) :
    F32.IsRound m (Real.log (1 + F32.val x)) (rndM m (mul64M m (extM m x) (f64w wTinyAt))) := by
  obtain ⟨cf, cv⟩ := cpWTinyAt
  obtain ⟨yf, yv⟩ := cp_mul_exact m hx cf (C := 2 ^ 27 + 2) (by rw [cv]; norm_num) (by norm_num)
    (by linarith only [h1])
  have h0 : F32.val x ≠ 0 := hn.ne
  obtain ⟨n, g1, g2⟩ := cp_cell_up hx h0
  rw [abs_of_neg hn] at g1 g2 h1
  set a := -F32.val x with had
  have ha : 0 < a := by linarith only [hn]
  have hs := log1p_ser (x := F32.val x) (by rw [abs_of_neg hn]; linarith only [h1])
  rw [abs_of_neg hn, ← had] at hs
  have hxa : F32.val x = -a := by rw [had]; ring
  rw [hxa] at hs
  have hlt : Real.log (1 + -a) < -a := by
    have := Real.log_lt_sub_one_of_pos (by linarith only [h1] : (0 : ℝ) < 1 + -a)
      (by linarith only [ha]); linarith only [this]
  have hneg : Real.log (1 + -a) < 0 := by linarith only [hlt, ha]
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 25) := by rw [sq]; exact mul_le_mul_of_nonneg_left h1.le ha.le
  have ha3 : a ^ 3 ≤ a * (1 / 2 ^ 50) := by
    have : a ^ 2 ≤ (1 / 2 ^ 25) ^ 2 := pow_le_pow_left₀ ha.le h1.le 2
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) ha.le
  have ha4 : a ^ 4 ≤ a * (1 / 2 ^ 75) := by
    have : a ^ 3 ≤ (1 / 2 ^ 25) ^ 3 := pow_le_pow_left₀ ha.le h1.le 3
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) ha.le
  have e2 : (-a) ^ 2 = a ^ 2 := by ring
  have e3 : (-a) ^ 3 = -a ^ 3 := by ring
  rw [e2, e3] at hs
  have hhi : -Real.log (1 + -a) < a * (1 + 1 / 2 ^ 25) := by
    have := (abs_le.1 hs).1; nlinarith only [this, ha2, ha3, ha4, ha]
  rw [hxa]
  refine cp_tiny_odd m h0 (by rw [abs_of_neg hn]; linarith only [h1]) cv (by norm_num) (by norm_num)
    yf yv (v := Real.log (1 + -a)) ⟨fun _ => hn, fun _ => hneg⟩ (n := n) ?_ ?_ ?_ ?_
  · rw [abs_of_neg hn, ← had, g1]; nlinarith only [ha]
  · rw [abs_of_neg hn, ← had]; nlinarith only [g2, ha]
  · rw [abs_of_neg hneg, g1]; linarith only [hlt]
  · rw [abs_of_neg hneg]; linarith only [g2, hhi]

end Mathri.Log1p
