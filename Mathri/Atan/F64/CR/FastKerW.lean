/-
The words of the binary64 `atan` fast-path core (`Mathri.Atan.a64K2`): the branch test against
`wTay2` reads `qh < 2^-8·(1 + 2^-7)`, and in the table branch the word `a64TW qh` (`qh` rounded to 7
significant bits) is that of a point `t = a64T2 k` of slot `k < 512`, which the index
`(tw - wT02) >>> 46` reads, with `|qh - t| ≤ 2^-7·qh` and `qh - t` a binary64 value
(as `Mathri.Atan.a64TW_spec` for the `p0` core).
-/
module

public import Mathri.Atan.F64.CR.FastInst
public import Mathri.Atan.F64.CoreW

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wordAbs_wTay2 : wordAbs wTay2 = 129 / 32768 := by unfold wordAbs wTay2; norm_num
private theorem wordAbs_wT02 : wordAbs wT02 = 1 / 256 := by unfold wordAbs wT02; norm_num

/-- The point of word `wT02 + j·2^46`. -/
def a64T2J (j : ℕ) : ℚ := 2 ^ (j / 64) * ((64 + j % 64 : ℕ) : ℚ) / 16384

/-- The branch test: below `wTay2`, `qh < 129/2048`. -/
theorem a64_tay2_lt {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 56 ≤ val x)
    (h : (bits64 x).toNat < wTay2) : val x < 129 / 32768 := by
  obtain ⟨-, hs, -⟩ := a64_word_pos fx h0
  rw [F64.sp64_bits] at h
  have := (word_cmp fx (c := wTay2) (by unfold wTay2; norm_num)).1 (by rw [Nat.mod_eq_of_lt hs]; exact h)
  rw [wordAbs_wTay2] at this
  exact (le_abs_self _).trans_lt this

/-- The point of index `j ∈ [1, 512]` is the value of the word `wT02 + j·2^46`. -/
private theorem wordAbs_a64T2J (j : ℕ) :
    wordAbs (wT02 + j * 2 ^ 46) = (a64T2J j : ℝ) := by
  unfold wordAbs a64T2J wT02
  have e1 : (0x3f70000000000000 + j * 2 ^ 46) / 2 ^ 52 = 1015 + j / 64 := by omega
  have e2 : (0x3f70000000000000 + j * 2 ^ 46) % 2 ^ 52 = j % 64 * 2 ^ 46 := by omega
  rw [e1, e2, show (((1015 + j / 64 : ℕ) : ℤ) - 1075) = ((j / 64 : ℕ) : ℤ) + (-60) by
    push_cast; ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  push_cast
  rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]
  ring

set_option maxRecDepth 8000 in
/-- **The table point.** In the table branch, `t = d64 (a64TW qh)` is finite, of value
`a64T2 k` for a slot `k < 512` that the index reads, within `2^-7·qh` of `qh`, with `qh - t`
a binary64 value, and `1/16 < t ≤ 1`. -/
theorem a64TW2_spec {qh : Binary64} (fqh : Fin64 qh) (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 1)
    (hb : ¬ (bits64 qh).toNat < wTay2) :
    ∃ k : ℕ, k < 512 ∧ Fin64 (d64 (a64TW qh).toNat) ∧
      val (d64 (a64TW qh).toNat) = (a64T2 k : ℝ) ∧
      (∀ T : List (BitVec 64), T.length = 512 →
        a64Tab T ((a64TW qh - BitVec.ofNat 64 wT02) >>> 46) =
          ExecFloat.Binary.ofNatBits (T.getD k 0).toNat) ∧
      |val qh - (a64T2 k : ℝ)| ≤ val qh / 2 ^ 7 ∧ OnGrid (val qh - (a64T2 k : ℝ)) ∧
      1 / 256 < (a64T2 k : ℝ) ∧ (a64T2 k : ℝ) ≤ 1 ∧ 129 / 32768 ≤ val qh := by
  obtain ⟨hn, hs, hv⟩ := a64_word_pos fqh h0
  rw [F64.sp64_bits] at hb
  set b := ExecFloat.Binary.toNatBits qh with hbd
  have hb1 : b ≤ wOne64 := by
    by_contra hc
    have := (word_cmp fqh (c := wOne64) (by unfold wOne64; norm_num)).2.2
      (by rw [Nat.mod_eq_of_lt hs]; omega)
    rw [wordAbs_wOne, abs_of_nonneg (by linarith only [h0])] at this
    linarith only [h1, this]
  have hq0 : 129 / 32768 ≤ val qh := by
    rw [hv, ← wordAbs_wTay2]
    rcases (show b = wTay2 ∨ wTay2 < b by omega) with h | h
    · rw [h]
    · exact (wordAbs_lt (by unfold wTay2; norm_num) h).le
  have hT := a64TW_toNat qh hs
  rw [← hbd] at hT
  set T := (a64TW qh).toNat with hTd
  unfold wTay2 at hb; unfold wOne64 at hb1
  -- the index
  set J := T / 2 ^ 46 - wT02 / 2 ^ 46 with hJd
  have hJ1 : 1 ≤ J := by unfold wT02 at hJd; omega
  have hJ2 : J ≤ 512 := by unfold wT02 at hJd; omega
  have hTJ : T = wT02 + J * 2 ^ 46 := by unfold wT02 at hJd ⊢; omega
  have hTlt : T < 2 ^ 63 := by unfold wT02 at hTJ; omega
  -- `t`
  have hTw : ExecFloat.Binary.toNatBits (d64 T) = T := toNatBits_ofNatBits_lt T (by omega)
  have hTn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (d64 T) % 2 ^ 63 := by
    rw [hTw, Nat.mod_eq_of_lt hTlt]; unfold wT02 at hTJ; omega
  have ftf : Fin64 (d64 T) := by
    show ExecFloat.Binary.isFinite (d64 T) = true
    rw [fin_iff_word64, hTw]; unfold wT02 at hTJ; omega
  have htv : val (d64 T) = wordAbs T := by
    rw [val_word ftf hTn, hTw, Nat.mod_eq_of_lt hTlt]; simp only [hTlt, ↓reduceIte, one_mul]
  have htJ : val (d64 T) = (a64T2J J : ℝ) := by rw [htv, hTJ, wordAbs_a64T2J J]
  set k := J % 512 with hkd
  have hTk : (a64T2 k : ℝ) = (a64T2J J : ℝ) := by
    unfold a64T2
    rcases (show J = 512 ∨ J < 512 by omega) with h | h
    · rw [show k = 0 by omega, h]; norm_num [a64T2J]
    · rw [show k = J by omega]; simp only [show J ≠ 0 by omega, ↓reduceIte, a64T2J]
  -- `qh - t`
  set E := b / 2 ^ 52 with hEd
  have hE1 : 1 ≤ E := by omega
  have hQ := wordAbs_eq_of (w := b) (E := E) (Or.inl rfl)
  have hTE := wordAbs_eq_of (w := T) (E := E) (by unfold wT02 at hTJ; omega)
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
  have ht0 : 1 / 256 < val (d64 T) := by
    rw [htv, ← wordAbs_wT02]; exact wordAbs_lt (by unfold wT02; norm_num) (by omega)
  have htk : val (d64 T) = (a64T2 k : ℝ) := htJ.trans hTk.symm
  rw [htk] at hdl hg ht0 ht1
  refine ⟨k, by omega, ftf, htk, fun Tb hTb => ?_, hdl, hg, ht0, ht1, hq0⟩
  have hidx : (((a64TW qh - BitVec.ofNat 64 wT02) >>> 46).setWidth 32).toNat % 512 = k := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, ← hTd]
    unfold wT02 at hTJ hJd ⊢
    omega
  unfold a64Tab
  rw [hTb, hidx]

end Mathri.Atan
