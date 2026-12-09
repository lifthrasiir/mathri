/-
The words of the binary64 `atan` core (`Mathri.Atan.a64Ker`): the branch test against `wTay`
reads `qh < 2^-4·(1 + 2^-7)`, and in the table branch the word `a64TW qh` (`qh` rounded to 7
significant bits) is that of a point `t = a64T k` of slot `k < 256`, which the index
`(tw - wT0) >>> 46` reads, with `|qh - t| ≤ 2^-7·qh` and `qh - t` a binary64 value.
-/
import Mathri.Atan.F64.P0.Table
import Mathri.F64.Scale

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `qh` as a number. -/
theorem bits64_toNat (x : Binary64) : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

set_option maxRecDepth 8000 in
/-- A finite `x ≥ 2^-56` has a positive normal word. -/
theorem a64_word_pos {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 56 ≤ val x) :
    2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧
      val x = wordAbs (ExecFloat.Binary.toNatBits x) := by
  have hw := toNatBits_lt64 x
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have h1 := abs_val_lt_of_word (x := x) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 56 := by norm_num
    exact absurd ((le_abs_self (val x)).trans_lt (h1.trans h2)) (not_lt.2 h0)
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    have := (sign_word fx hn).2 (by omega)
    have : (0 : ℝ) < 1 / 2 ^ 56 := by norm_num
    linarith
  refine ⟨by omega, hs, ?_⟩
  rw [val_word fx hn, Nat.mod_eq_of_lt hs]; simp only [hs, ↓reduceIte, one_mul]

theorem wordAbs_wTay : wordAbs wTay = 129 / 2048 := by unfold wordAbs wTay; norm_num
theorem wordAbs_wT0 : wordAbs wT0 = 1 / 16 := by unfold wordAbs wT0; norm_num
theorem wordAbs_wOne : wordAbs wOne64 = 1 := by unfold wordAbs wOne64; norm_num

set_option maxRecDepth 8000 in
/-- The word `wOne64` is `1`. -/
theorem wOne64_spec : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have hw : ExecFloat.Binary.toNatBits (d64 wOne64) = wOne64 :=
    toNatBits_ofNatBits_lt _ (by unfold wOne64; norm_num)
  have hf : Fin64 (d64 wOne64) := by
    show ExecFloat.Binary.isFinite (d64 wOne64) = true
    rw [fin_iff_word64, hw]; unfold wOne64; norm_num
  refine ⟨hf, ?_⟩
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (d64 wOne64) % 2 ^ 63 := by
    rw [hw]; unfold wOne64; norm_num
  rw [val_word hf hn, hw, show wOne64 % 2 ^ 63 = wOne64 by unfold wOne64; norm_num, wordAbs_wOne]
  simp [wOne64]

/-- The branch test: below `wTay`, `qh < 129/2048`. -/
theorem a64_tay_lt {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 56 ≤ val x)
    (h : (bits64 x).toNat < wTay) : val x < 129 / 2048 := by
  obtain ⟨-, hs, -⟩ := a64_word_pos fx h0
  rw [bits64_toNat] at h
  have := (word_cmp fx (c := wTay) (by unfold wTay; norm_num)).1 (by rw [Nat.mod_eq_of_lt hs]; exact h)
  rw [wordAbs_wTay] at this
  exact (le_abs_self _).trans_lt this

/-- A normal word in binade `E` or at the bottom of binade `E + 1`, against binade `E`'s
spacing. -/
theorem wordAbs_eq_of {w E : ℕ}
    (h : w / 2 ^ 52 = E ∨ (w / 2 ^ 52 = E + 1 ∧ w % 2 ^ 52 = 0)) :
    wordAbs w = (((w : ℤ) - ((E : ℤ) - 1) * 2 ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
  unfold wordAbs
  rcases h with h | ⟨h, h'⟩
  · rw [h]
    congr 1
    have : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℤ) = (w : ℤ) - ((E : ℤ) - 1) * 2 ^ 52 := by
      push_cast; omega
    rw [← this]; norm_cast
  · rw [h, h']
    have e1 : ((w : ℤ) - ((E : ℤ) - 1) * 2 ^ 52 : ℤ) = 2 * 2 ^ 52 := by omega
    rw [e1, show (((E + 1 : ℕ) : ℤ) - 1075) = ((E : ℤ) - 1075) + 1 by push_cast; ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast; ring

/-- `t`'s word: `qh`'s rounded to a multiple of `2^46`. -/
theorem a64TW_toNat (x : Binary64) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    (a64TW x).toNat = (ExecFloat.Binary.toNatBits x + 2 ^ 45) / 2 ^ 46 * 2 ^ 46 := by
  unfold a64TW
  rw [show (0xffffc00000000000#64 : BitVec 64) = BitVec.allOnes 64 <<< 46 by decide,
    ← BitVec.shiftLeft_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hw := toNatBits_lt64 x
  rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by norm_num : 0x200000000000 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x + 0x200000000000 < 2 ^ 64)]
  have h2 : (ExecFloat.Binary.toNatBits x + 0x200000000000) / 2 ^ 46 * 2 ^ 46 < 2 ^ 64 := by
    have := Nat.div_mul_le_self (ExecFloat.Binary.toNatBits x + 0x200000000000) (2 ^ 46); omega
  rw [Nat.mod_eq_of_lt h2]
  norm_num

/-- The point of index `j ∈ [1, 256]` is the value of the word `wT0 + j·2^46`. -/
theorem wordAbs_a64TJ (j : ℕ) :
    wordAbs (wT0 + j * 2 ^ 46) = (a64TJ j : ℝ) := by
  unfold wordAbs a64TJ wT0
  have e1 : (0x3fb0000000000000 + j * 2 ^ 46) / 2 ^ 52 = 1019 + j / 64 := by omega
  have e2 : (0x3fb0000000000000 + j * 2 ^ 46) % 2 ^ 52 = j % 64 * 2 ^ 46 := by omega
  rw [e1, e2, show (((1019 + j / 64 : ℕ) : ℤ) - 1075) = ((j / 64 : ℕ) : ℤ) + (-56) by
    push_cast; ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  push_cast
  rw [show (2 : ℝ) ^ (-56 : ℤ) = 1 / 2 ^ 56 by norm_num]
  ring

set_option maxRecDepth 8000 in
/-- **The table point.** In the table branch, `t = d64 (a64TW qh)` is finite, of value
`a64T k` for a slot `k < 256` that the index reads, within `2^-7·qh` of `qh`, with `qh - t`
a binary64 value, and `1/16 < t ≤ 1`. -/
theorem a64TW_spec {qh : Binary64} (fqh : Fin64 qh) (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 1)
    (hb : ¬ (bits64 qh).toNat < wTay) :
    ∃ k : ℕ, k < 256 ∧ Fin64 (d64 (a64TW qh).toNat) ∧
      val (d64 (a64TW qh).toNat) = (a64T k : ℝ) ∧
      (∀ T : List (BitVec 64), T.length = 256 →
        a64Tab T ((a64TW qh - BitVec.ofNat 64 wT0) >>> 46) =
          ExecFloat.Binary.ofNatBits (T.getD k 0).toNat) ∧
      |val qh - (a64T k : ℝ)| ≤ val qh / 2 ^ 7 ∧ OnGrid (val qh - (a64T k : ℝ)) ∧
      1 / 16 < (a64T k : ℝ) ∧ (a64T k : ℝ) ≤ 1 ∧ 129 / 2048 ≤ val qh := by
  obtain ⟨hn, hs, hv⟩ := a64_word_pos fqh h0
  rw [bits64_toNat] at hb
  set b := ExecFloat.Binary.toNatBits qh with hbd
  have hb1 : b ≤ wOne64 := by
    by_contra hc
    have := (word_cmp fqh (c := wOne64) (by unfold wOne64; norm_num)).2.2
      (by rw [Nat.mod_eq_of_lt hs]; omega)
    rw [wordAbs_wOne, abs_of_nonneg (by linarith only [h0])] at this
    linarith only [h1, this]
  have hq0 : 129 / 2048 ≤ val qh := by
    rw [hv, ← wordAbs_wTay]
    rcases (show b = wTay ∨ wTay < b by omega) with h | h
    · rw [h]
    · exact (wordAbs_lt (by unfold wTay; norm_num) h).le
  have hT := a64TW_toNat qh hs
  rw [← hbd] at hT
  set T := (a64TW qh).toNat with hTd
  unfold wTay at hb; unfold wOne64 at hb1
  -- the index
  set J := T / 2 ^ 46 - wT0 / 2 ^ 46 with hJd
  have hJ1 : 1 ≤ J := by unfold wT0 at hJd; omega
  have hJ2 : J ≤ 256 := by unfold wT0 at hJd; omega
  have hTJ : T = wT0 + J * 2 ^ 46 := by unfold wT0 at hJd ⊢; omega
  have hTlt : T < 2 ^ 63 := by unfold wT0 at hTJ; omega
  -- `t`
  have hTw : ExecFloat.Binary.toNatBits (d64 T) = T := toNatBits_ofNatBits_lt T (by omega)
  have hTn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (d64 T) % 2 ^ 63 := by
    rw [hTw, Nat.mod_eq_of_lt hTlt]; unfold wT0 at hTJ; omega
  have ftf : Fin64 (d64 T) := by
    show ExecFloat.Binary.isFinite (d64 T) = true
    rw [fin_iff_word64, hTw]; unfold wT0 at hTJ; omega
  have htv : val (d64 T) = wordAbs T := by
    rw [val_word ftf hTn, hTw, Nat.mod_eq_of_lt hTlt]; simp only [hTlt, ↓reduceIte, one_mul]
  have htJ : val (d64 T) = (a64TJ J : ℝ) := by rw [htv, hTJ, wordAbs_a64TJ J]
  set k := J % 256 with hkd
  have hTk : (a64T k : ℝ) = (a64TJ J : ℝ) := by
    unfold a64T
    rcases (show J = 256 ∨ J < 256 by omega) with h | h
    · rw [show k = 0 by omega, h]; norm_num [a64TJ]
    · rw [show k = J by omega]; simp only [show J ≠ 0 by omega, ↓reduceIte]
  -- `qh - t`
  set E := b / 2 ^ 52 with hEd
  have hE1 : 1 ≤ E := by omega
  have hQ := wordAbs_eq_of (w := b) (E := E) (Or.inl rfl)
  have hTE := wordAbs_eq_of (w := T) (E := E) (by unfold wT0 at hTJ; omega)
  have hdiff : val qh - val (d64 T) = (((b : ℤ) - T : ℤ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
    rw [hv, htv, hQ, hTE]; push_cast; ring
  have hbT : |(b : ℤ) - T| ≤ 2 ^ 45 := by
    rw [abs_le]; constructor <;> omega
  have hp := two_zpow_pos ((E : ℤ) - 1075)
  have hQb : (2 : ℝ) ^ 52 * (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ val qh := by
    rw [hv, hQ]
    apply mul_le_mul_of_nonneg_right _ hp.le
    have : (2 ^ 52 : ℤ) ≤ (b : ℤ) - ((E : ℤ) - 1) * 2 ^ 52 := by omega
    exact_mod_cast this
  have hdl : |val qh - val (d64 T)| ≤ val qh / 2 ^ 7 := by
    rw [hdiff, abs_mul, abs_of_pos hp]
    have : |(((b : ℤ) - T : ℤ) : ℝ)| ≤ 2 ^ 45 := by
      rw [← Int.cast_abs]; exact_mod_cast hbT
    have := mul_le_mul_of_nonneg_right this hp.le
    linarith only [hQb, this]
  have hg : OnGrid (val qh - val (d64 T)) := by
    rw [hdiff]
    exact onGrid_of_int _ _ (by omega) (by omega)
  have ht1 : val (d64 T) ≤ 1 := by
    rw [htv, ← wordAbs_wOne]
    rcases (show T = wOne64 ∨ T < wOne64 by unfold wOne64; omega) with h | h
    · rw [h]
    · exact (wordAbs_lt (by omega) h).le
  have ht0 : 1 / 16 < val (d64 T) := by
    rw [htv, ← wordAbs_wT0]; exact wordAbs_lt (by unfold wT0; norm_num) (by omega)
  have htk : val (d64 T) = (a64T k : ℝ) := htJ.trans hTk.symm
  rw [htk] at hdl hg ht0 ht1
  refine ⟨k, by omega, ftf, htk, fun Tb hTb => ?_, hdl, hg, ht0, ht1, hq0⟩
  have hidx : (((a64TW qh - BitVec.ofNat 64 wT0) >>> 46).setWidth 32).toNat % 256 = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, ← hTd]
    unfold wT0 at hTJ hJd ⊢
    omega
  unfold a64Tab
  rw [hTb, hidx]

end Mathri.Atan
