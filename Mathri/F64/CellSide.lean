/-
The two binary64 neighbours of a real `y` from a rounding `r` of a real `z` in the same open cell of the 54-bit grid, in
any rounding mode: `r` is the one below `y` where `z - r > 0` and the one above where `z - r < 0` (`side_encl`). So a
computed `ρ` with the sign of `z - r` gives the words of both, `bits(r) - s` and `bits(r) - s + 1` with `s` the sign bit
of `ρ`, with no test of the mode.
-/
module

public import Mathri.F64.Cell
public import Mathri.F64.EndsX
public import Mathri.F64.Scale
public import Mathri.IR.Mode
import Mathri.F64.Bits
import Mathri.F64.CellIn
import Mathri.F64.Interval
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The value of the word `n`, positive and normal. -/
private theorem word_val {n : ℕ} (h1 : 2 ^ 52 ≤ n) (h2 : n < 2047 * 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits n : Binary64) = wordAbs n := by
  have f := fin_of_word (n := n) (by omega)
  have b := bits_lt64 n (by omega)
  refine ⟨f, ?_⟩
  rw [val_eq_wordVal f (by rw [b]; omega), b, wordVal, ite_eq_right (by omega)]

/-- Neighbouring positive words enclose strictly what is between their values. -/
theorem enclX_words {n : ℕ} {v : ℝ} (h1 : 2 ^ 52 ≤ n) (h2 : n + 1 < 2047 * 2 ^ 52)
    (hl : wordAbs n < v) (hh : v < wordAbs (n + 1)) :
    EnclX (ExecFloat.Binary.ofNatBits n) (ExecFloat.Binary.ofNatBits (n + 1)) v := by
  obtain ⟨f1, v1⟩ := word_val h1 (by omega)
  obtain ⟨f2, v2⟩ := word_val (n := n + 1) (by omega) h2
  have b1 := bits_lt64 n (by omega)
  have b2 := bits_lt64 (n + 1) (by omega)
  have p : 0 < wordAbs n := (two_zpow_pos _).trans_le (wordAbs_bounds n).1
  have gap : ∀ z : Binary64, Fin64 z → wordAbs n < val z → val z < wordAbs (n + 1) → False :=
    fun z fz z1 z2 => by
      have z0 : ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
        by_contra hn
        linarith only [(val_word_sign z fz).2.1 (not_lt.1 hn), z1, p]
      have a := word_lt_of_val f1 fz (by rw [b1]; omega) z0 (by rw [v1]; exact z1)
      have b := word_lt_of_val fz f2 z0 (by rw [b2]; omega) (by rw [v2]; exact z2)
      rw [b1] at a; rw [b2] at b; omega
  refine ⟨⟨.inr ⟨f1, by rw [v1]; exact hl.le⟩, .inr ⟨f2, by rw [v2]; exact hh.le⟩, fun z fz k1 k2 => ?_⟩,
    fun _ z fz k => gap z fz (by rw [k]; exact hl) (by rw [k]; exact hh),
    fun _ _ k => absurd k (by rw [v1]; exact p.ne'),
    fun k => absurd (p.trans hl) (not_lt.2 k.le)⟩
  rcases k1 with k1 | ⟨-, k1⟩
  · exact absurd (k1 ▸ f1) (by decide)
  rcases k2 with k2 | ⟨-, k2⟩
  · exact absurd (k2 ▸ f2) (by decide)
  exact gap z fz (by rwa [← v1]) (by rwa [← v2])

/-- The even points are the values of the words. -/
private theorem g54_word {n : ℕ} (h1 : 2 ^ 52 ≤ n) (h2 : n < 2045 * 2 ^ 52) : g54 (2 * n) = wordAbs n := by
  obtain ⟨-, v⟩ := val_cellWord false (k := n) (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul] at v
  rw [← v]; exact (word_val h1 (by omega)).2

/-- A finite positive binary64 by its value. -/
private theorem word_of_val {r : Binary64} {n : ℕ} (fr : Fin64 r) (h1 : 2 ^ 52 ≤ n) (h2 : n < 2047 * 2 ^ 52)
    (h : val r = wordAbs n) : ExecFloat.Binary.toNatBits r = n := by
  have p : 0 < wordAbs n := (two_zpow_pos _).trans_le (wordAbs_bounds n).1
  have s : ExecFloat.Binary.toNatBits r < 2 ^ 63 := by
    by_contra hn
    linarith only [(val_word_sign r fr).2.1 (not_lt.1 hn), h, p]
  have e : wordVal (ExecFloat.Binary.toNatBits r) = wordVal n := by
    rw [← val_eq_wordVal fr s, h, wordVal, ite_eq_right (by omega)]
  rcases Nat.lt_trichotomy (ExecFloat.Binary.toNatBits r) n with k | k | k
  · exact absurd e (wordVal_lt k).ne
  · exact k
  · exact absurd e (wordVal_lt k).ne'

/-- **The neighbours of `y`** from a rounding `r` of `z` in the cell of `y`, and a `ρ` of the sign of `z - r`. -/
theorem side_encl (m : Mode) {y z : ℝ} {r ρ : Binary64} {c : ℕ} (z1 : g54 c < z) (z2 : z < g54 (c + 1))
    (y1 : g54 c < y) (y2 : y < g54 (c + 1)) (lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ y) (hi : y ≤ 2 ^ (1000 : ℤ))
    (fr : Fin64 r) (vr : val r = Model.roundAt fmt z m) (fρ : Fin64 ρ) (p1 : 0 < z - val r → 0 < val ρ)
    (p2 : z - val r < 0 → val ρ < 0) :
    EnclX (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) -
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ρ) >>> 63)).toNat)
      (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) -
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ρ) >>> 63) + 1#64).toNat) y := by
  obtain ⟨o1, -, o3⟩ := g54_order c
  obtain ⟨n, hn⟩ : ∃ n, n = c / 2 := ⟨_, rfl⟩
  rw [show c - c % 2 = 2 * n by omega] at o1 o3
  -- the word `n` is normal and below `2^1000`
  have n1 : 2 ^ 52 ≤ n := by
    by_contra h
    have g : g54 (2 * n + 2) ≤ 2 ^ (-1022 : ℤ) := by
      unfold g54
      have e : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 53 * 2 ^ (-1075 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      split_ifs with k
      · rw [e]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.le) (two_zpow_pos _).le
      · rw [show 2 * n + 2 = 2 ^ 53 by omega]; norm_num
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [y2, o3, g, lo, this]
  have n2 : n < 2024 * 2 ^ 52 := by
    by_contra h
    have k : (2 : ℝ) ^ (1001 : ℤ) ≤ g54 (2 * n) := by
      unfold g54
      rw [ite_eq_right (by omega)]
      refine le_trans ?_ (mul_le_mul (show (2 : ℝ) ^ 53 ≤ ((2 ^ 53 + 2 * n % 2 ^ 53 : ℕ) : ℝ) by
        exact_mod_cast Nat.le_add_right _ _) (zpow_le_zpow_right₀ (by norm_num)
          (show (948 : ℤ) ≤ ((2 * n / 2 ^ 53 : ℕ) : ℤ) - 1076 by omega)) (two_zpow_pos _).le (by positivity))
      norm_num
    have : (2 : ℝ) ^ (1001 : ℤ) = 2 * 2 ^ (1000 : ℤ) := by
      rw [show (1001 : ℤ) = 1000 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    linarith only [k, o1, y1, hi, this, two_zpow_pos 1000]
  have g1 := g54_word n1 (by omega)
  have g2 := g54_word (n := n + 1) (by omega) (by omega)
  rw [show 2 * (n + 1) = 2 * n + 2 by ring] at g2
  have E := enclX_words (v := y) n1 (by omega) (by linarith only [g1, o1, y1]) (by linarith only [g2, o3, y2])
  -- the sign of `ρ`
  have hρ := toNatBits_lt64 ρ
  have sρ : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ρ) >>> 63).toNat =
      ExecFloat.Binary.toNatBits ρ / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hρ, Nat.shiftRight_eq_div_pow]
  rw [roundAt_cell m c z1 z2] at vr
  have key : (ExecFloat.Binary.toNatBits r = n ∧ ExecFloat.Binary.toNatBits ρ < 2 ^ 63) ∨
      (ExecFloat.Binary.toNatBits r = n + 1 ∧ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits ρ) := by
    have sel : cellSel m c = 2 * n ∨ cellSel m c = 2 * n + 2 := by
      unfold cellSel; cases m <;> dsimp only <;> omega
    rcases sel with e | e <;> rw [e] at vr
    · refine .inl ⟨word_of_val fr n1 (by omega) (vr.trans g1), ?_⟩
      by_contra h
      linarith only [(val_word_sign ρ fρ).2.1 (not_lt.1 h), p1 (by linarith only [vr, o1, z1])]
    · refine .inr ⟨word_of_val fr (by omega) (by omega) (vr.trans g2), ?_⟩
      by_contra h
      linarith only [(val_word_sign ρ fρ).1 (not_le.1 h), p2 (by linarith only [vr, o3, z2])]
  have lw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) -
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ρ) >>> 63)).toNat = n := by
    rw [BitVec.toNat_sub, sρ, BitVec.toNat_ofNat]
    clear E g1 g2 sρ vr o1 o3
    omega
  rw [BitVec.toNat_add, lw, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact E

end Mathri.F64
