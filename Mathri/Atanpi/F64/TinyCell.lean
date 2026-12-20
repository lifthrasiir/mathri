/-
Words and cells of the grid of binary64 values and midpoints (`Mathri.F64.g54`) for the tiny path
of `atanpi` and `asinpi` (`Mathri.Atanpi.LinTiny`):

* `g54_lo`: below `2^54` the cell points are `n·2^-1075` (the subnormals and the least binade);
* `word_g54`: the positive word `j` is the binary64 `g54 (2j)`;
* `rn_cell`: a real in the open cell `n` rounds to nearest to the word `⌊(n + 1)/2⌋`;
* `between_encl`: a binary64 `c > 0` and its successor `u` around `a`, with `Y` within `B` of `a`
  and no binary64 within `B` of `Y`: `endsSF c (bits c)` encloses `Y`; `between_encl_neg` with
  the sign bit on `c`.
-/
module

public import Mathri.F64.Cell
public import Mathri.F64.EndsS
public import Mathri.F64.Interval
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The cell points below `2^54`. -/
theorem g54_lo {n : ℕ} (hn : n < 2 ^ 54) : g54 n = (n : ℝ) * 2 ^ (-1075 : ℤ) := by
  unfold g54
  split_ifs with h
  · rfl
  · have h1 : n / 2 ^ 53 = 1 := by omega
    rw [h1, show ((2 ^ 53 + n % 2 ^ 53 : ℕ) : ℝ) = (n : ℝ) by congr 1; omega]
    norm_num

/-- The cell points are positive from `1` on. -/
theorem g54_pos {n : ℕ} (hn : 1 ≤ n) : 0 < g54 n := by
  unfold g54
  split_ifs
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  · positivity

/-- The cell `n` lies between the binary64 values below and above it. -/
theorem g54_bracket (n : ℕ) : g54 (n - n % 2) ≤ g54 n ∧ g54 (n + 1) ≤ g54 (n - n % 2 + 2) := by
  obtain ⟨N, K, -, hN, -, hpar, hg⟩ := g54_scale (n - n % 2)
  have hNe : N % 2 = 0 := by omega
  have hK : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have g0 := hg 0 (by norm_num) (by omega)
  have g1 := hg 1 (by norm_num) (by omega)
  have g2 := hg 2 (by norm_num) (by omega)
  rw [Nat.add_zero, Nat.add_zero] at g0
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h, Nat.sub_zero] at g0 g1 g2 ⊢
    refine ⟨le_rfl, ?_⟩
    rw [g1, g2]
    gcongr; norm_num
  · rw [h] at g0 g1 g2 ⊢
    have g1' : g54 n = ((N + 1 : ℕ) : ℝ) * 2 ^ K := by rw [← g1]; congr 1; omega
    have g2' : g54 (n + 1) = ((N + 2 : ℕ) : ℝ) * 2 ^ K := by rw [← g2]; congr 1; omega
    rw [g0, g1', g2', g2]
    refine ⟨?_, le_rfl⟩
    gcongr; norm_num

/-- **The positive word `j`** is the binary64 `g54 (2j)`. -/
theorem word_g54 {j : ℕ} (hj : j < 0x7ff0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits j : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits j : Binary64) = g54 (2 * j) := by
  by_cases h : j < 2 ^ 52
  · obtain ⟨f, v⟩ := val_sub_word h
    refine ⟨f, ?_⟩
    rw [v, g54_lo (by omega)]
    push_cast
    rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (by norm_num)]
    ring
  · obtain ⟨f, v⟩ := val_ofNatBits_normal false (j / 2 ^ 52) (j % 2 ^ 52) (by omega) (by omega)
      (Nat.mod_lt _ (by norm_num))
    have hw : (if false = true then 2 ^ 63 else 0) + j / 2 ^ 52 * 2 ^ 52 + j % 2 ^ 52 = j := by
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    rw [hw] at f v
    refine ⟨f, ?_⟩
    rw [v]
    have hc : ¬ 2 * j < 2 ^ 53 := by omega
    have e1 : (2 * j) % 2 ^ 53 = 2 * (j % 2 ^ 52) := by omega
    have e2 : 2 * j / 2 ^ 53 = j / 2 ^ 52 := by omega
    unfold g54
    simp only [hc, ↓reduceIte, Bool.false_eq_true, one_mul]
    rw [e1, e2]
    generalize j / 2 ^ 52 = E
    generalize j % 2 ^ 52 = F
    push_cast
    rw [show (E : ℤ) - 1075 = ((E : ℤ) - 1076) + 1 by ring,
      zpow_add₀ (by norm_num)]
    ring

/-- **Rounding to nearest in a cell**: a real strictly inside the cell `n` rounds to the word
`⌊(n + 1)/2⌋`. -/
theorem rn_cell {n : ℕ} (hn : n < 2 * 0x7ff0000000000000 - 1) {a : ℝ} (h1 : g54 n < a)
    (h2 : a < g54 (n + 1)) :
    Fin64 (ExecFloat.Binary.ofNatBits ((n + 1) / 2) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((n + 1) / 2) : Binary64) = Model.roundAt fmt a := by
  obtain ⟨f, v⟩ := word_g54 (j := (n + 1) / 2) (by omega)
  refine ⟨f, ?_⟩
  rw [v, roundAt_cell .nearest n h1 h2, show cellSel .nearest n = 2 * ((n + 1) / 2) from (show cellSel .nearest n = n + n % 2 from rfl).trans (by omega)]

/-- **Between a binary64 and its successor**: `c > 0`, `u` the next word, `a` strictly between
them and `Y` within `B` of `a`, with no binary64 within `B` of `Y`: `Y` is strictly between `c`
and `u`, and no binary64 lies strictly between `c` and `Y`. -/
theorem between_pos {c : Binary64} {a Y B : ℝ} (fc : Fin64 c) (c0 : 0 < val c)
    (fu : Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64))
    (h1 : val c < a) (h2 : a < val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64))
    (hY : |a - Y| ≤ B) (hax : ∀ f : Binary64, Fin64 f → B < |val f - Y|) :
    val c < Y ∧ Gap c Y := by
  set u : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)
  have hY' := abs_le.1 hY
  have hcY : val c < Y := by
    by_contra hn
    rw [not_lt] at hn
    have := hax c fc
    rw [abs_of_nonneg (by linarith only [hn])] at this
    linarith only [this, h1, hY'.2]
  have huY : Y < val u := by
    by_contra hn
    rw [not_lt] at hn
    have := hax u fu
    rw [abs_of_nonpos (by linarith only [hn])] at this
    linarith only [this, h2, hY'.1]
  obtain ⟨-, hnext⟩ := next_spec fc c0
  refine ⟨hcY, fun z fz => ⟨fun hcz => ?_, fun hzc => by linarith only [hzc, hcY]⟩⟩
  obtain ⟨-, hz⟩ := hnext z fz hcz
  linarith only [hz, huY]

/-- **The ends enclose `Y`**, positive `c`. -/
theorem between_encl {c : Binary64} {a Y B : ℝ} (fc : Fin64 c) (c0 : 0 < val c)
    (fu : Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64))
    (h1 : val c < a) (h2 : a < val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64))
    (hY : |a - Y| ≤ B) (hax : ∀ f : Binary64, Fin64 f → B < |val f - Y|) :
    Encl (endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))).1
      (endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))).2 Y := by
  obtain ⟨cY, gap⟩ := between_pos fc c0 fu h1 h2 hY hax
  exact ends_encl_gapS fc c0.ne' (signW_of_val fc c0.ne' (fun _ => by linarith only [cY])
    (fun h => absurd h (not_lt.2 c0.le))) gap

/-- **The ends enclose `Y`**, negative `c`: `c` the negation of a positive `c'` whose successor
`u` lies above `a`, and `-Y` within `B` of `a`. -/
theorem between_encl_neg {c c' : Binary64} {a Y B : ℝ} (fc' : Fin64 c') (c0 : 0 < val c')
    (fc : Fin64 c) (hcc : val c = -val c')
    (fu : Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c' + 1) : Binary64))
    (h1 : val c' < a) (h2 : a < val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c' + 1) : Binary64))
    (hY : |a - -Y| ≤ B) (hax : ∀ f : Binary64, Fin64 f → B < |val f - Y|) :
    Encl (endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))).1
      (endsSF c (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c))).2 Y := by
  have hax' : ∀ f : Binary64, Fin64 f → B < |val f - -Y| := by
    intro f ff
    have := hax (-f) (neg_fin ff)
    rwa [val_neg ff, show -val f - Y = -(val f - -Y) by ring, abs_neg] at this
  obtain ⟨cY, gap⟩ := between_pos fc' c0 fu h1 h2 hY hax'
  have gap' := gap_neg gap (show val c = -val c' from hcc)
  rw [neg_neg] at gap'
  have cn : val c < 0 := by linarith only [c0, hcc]
  exact ends_encl_gapS fc cn.ne (signW_of_val fc cn.ne (fun h => absurd h (not_lt.2 cn.le))
    (fun _ => by linarith only [cY, hcc])) gap'

end Mathri.Atanpi
