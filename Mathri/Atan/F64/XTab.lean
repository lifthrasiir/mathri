/-
The extended table of the binary64 `atan` (`Mathri.Atan.F64.XData`): the double-double `Th + Tl`
of `arctan t` on the points `t = a64T2 k`, `1 ≤ k ≤ 1023` (`2^-8 < t < 256`), each within
`2^-100·arctan t` (`a64X_tab`), and the table point of an argument `a < 255` outside the Taylor
range: `t = d64 (a64TW a)`, `a` rounded to 7 significant bits, the value of slot `k` that the index
`(tw - wT02) >>> 46` reads, with `|a - t| ≤ 2^-7·a` and `a - t` a binary64 value (`a64TWX_spec`,
as `Mathri.Atan.a64TW2_spec` below `1`).
-/
module

public import Mathri.Atan.F64.XData
import Mathri.Atan.F64.CR.FastKerW
import Mathri.Atan.F64.CoreW

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `255`: below it, the extended table (`a` rounds to a point below `256`). -/
def wX255 : Nat := 0x406fe00000000000

/-- The facts of a table slot: both words finite, `0 < Th`, `|Tl| ≤ 2^-52·Th`, and `Th + Tl`
within `2^-100·arctan t`. -/
def A64Slot (h l : BitVec 64) (t : ℝ) : Prop :=
  Fin64 (d64 h.toNat) ∧ Fin64 (d64 l.toNat) ∧ 0 < val (d64 h.toNat) ∧
    |val (d64 l.toNat)| ≤ val (d64 h.toNat) / 2 ^ 52 ∧
    |val (d64 h.toNat) + val (d64 l.toNat) - Real.arctan t| ≤ Real.arctan t / 2 ^ 100

/-- A slot that passes `a64SlotOK2` (as in `Mathri.Atan.F64.CR.FastTable`). -/
private theorem a64SlotOK2_slot {d k : ℕ} {h l : BitVec 64} (hS : a64SlotOK2 d k h l = true) :
    A64Slot h l (a64T2 k) := by
  unfold a64SlotOK2 at hS
  cases hh : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits h.toNat : Binary64) with
  | none => rw [hh] at hS; exact absurd hS (by simp)
  | some th =>
  cases hl : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits l.toNat : Binary64) with
  | none => rw [hh, hl] at hS; exact absurd hS (by simp)
  | some tl =>
  rw [hh, hl] at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, hth⟩, htl⟩ := hS
  obtain ⟨fh, vh⟩ := of_toRat? hh
  obtain ⟨fl, vl⟩ := of_toRat? hl
  refine ⟨fh, fl, ?_, ?_, ?_⟩
  · rw [vh]; exact_mod_cast hth
  · rw [vh, vl]; exact_mod_cast htl
  · rw [vh, vl]
    obtain ⟨c1, c2⟩ := FloatLib.Numerics.Enclosure.contains_atan (a64T2 k) d
    have h1' : |((th + tl : ℚ) : ℝ) - (FloatLib.Numerics.Enclosure.atan (a64T2 k) d).lo| ≤
        ((FloatLib.Numerics.Enclosure.atan (a64T2 k) d).lo : ℝ) / 2 ^ 100 := by
      exact_mod_cast h1
    have h2' : |((th + tl : ℚ) : ℝ) - (FloatLib.Numerics.Enclosure.atan (a64T2 k) d).hi| ≤
        ((FloatLib.Numerics.Enclosure.atan (a64T2 k) d).lo : ℝ) / 2 ^ 100 := by
      exact_mod_cast h2
    push_cast at h1' h2'
    exact a64_close_of_encl c1 c2 h1' h2'

set_option maxRecDepth 100000 in
theorem a64X_lenH : F64.XData.Th.length = 1024 := by
  unfold F64.XData.Th
  rw [List.length_append, F64.CR.FastData.inst.lenH]; rfl

set_option maxRecDepth 100000 in
theorem a64X_lenL : F64.XData.Tl.length = 1024 := by
  unfold F64.XData.Tl
  rw [List.length_append, F64.CR.FastData.inst.lenL]; rfl

/-- **The table**: every slot `k < 1024` holds `arctan (a64T2 k)` within `2^-100`. -/
theorem a64X_tab {k : ℕ} (hk : k < 1024) :
    A64Slot (F64.XData.Th.getD k 0) (F64.XData.Tl.getD k 0) (a64T2 k) := by
  rcases Nat.lt_or_ge k 512 with h | h
  · have eH : F64.XData.Th.getD k 0 = F64.CR.FastData.W.Th.getD k 0 := by
      unfold F64.XData.Th
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by rw [F64.CR.FastData.inst.lenH]; exact h), ← List.getD_eq_getElem?_getD]
    have eL : F64.XData.Tl.getD k 0 = F64.CR.FastData.W.Tl.getD k 0 := by
      unfold F64.XData.Tl
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by rw [F64.CR.FastData.inst.lenL]; exact h), ← List.getD_eq_getElem?_getD]
    rw [eH, eL]
    exact F64.CR.FastData.inst.tab k h
  · exact a64SlotOK2_slot (F64.XData.tabExt k h (by omega))

private theorem wordAbs_wTay2' : wordAbs wTay2 = 129 / 32768 := by unfold wordAbs wTay2; norm_num
private theorem wordAbs_wT02' : wordAbs wT02 = 1 / 256 := by unfold wordAbs wT02; norm_num
theorem wordAbs_wX255 : wordAbs wX255 = 255 := by unfold wordAbs wX255; norm_num

/-- The word of `256`. -/
def w256 : Nat := 0x4070000000000000

theorem wordAbs_w256 : wordAbs w256 = 256 := by unfold wordAbs w256; norm_num

/-- The point of word `wT02 + j·2^46`, `1 ≤ j`, is `a64T2 j`. -/
private theorem wordAbs_a64T2X (j : ℕ) (hj : j ≠ 0) :
    wordAbs (wT02 + j * 2 ^ 46) = (a64T2 j : ℝ) := by
  unfold wordAbs a64T2 wT02
  have e1 : (0x3f70000000000000 + j * 2 ^ 46) / 2 ^ 52 = 1015 + j / 64 := by omega
  have e2 : (0x3f70000000000000 + j * 2 ^ 46) % 2 ^ 52 = j % 64 * 2 ^ 46 := by omega
  rw [e1, e2, show (((1015 + j / 64 : ℕ) : ℤ) - 1075) = ((j / 64 : ℕ) : ℤ) + (-60) by
    push_cast; ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  simp only [hj, ↓reduceIte]
  push_cast
  rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]
  ring

set_option maxRecDepth 8000 in
/-- **The table point** of `a` with `wTay2 ≤ word(a) < wX255`: `t = d64 (a64TW a)` is finite, of
value `a64T2 k` for a slot `1 ≤ k ≤ 1023` that the index reads, within `2^-7·a` of `a`, with `a - t`
a binary64 value, and `1/256 < t ≤ 256`. -/
theorem a64TWX_spec {qh : Binary64} (fqh : Fin64 qh) (h0 : 1 / 2 ^ 56 ≤ val qh)
    (hb : ¬ (bits64 qh).toNat < wTay2) (hb1 : (bits64 qh).toNat < wX255) :
    ∃ k : ℕ, k < 1024 ∧ Fin64 (d64 (a64TW qh).toNat) ∧
      val (d64 (a64TW qh).toNat) = (a64T2 k : ℝ) ∧
      (∀ T : List (BitVec 64), T.length = 1024 →
        a64Tab T ((a64TW qh - BitVec.ofNat 64 wT02) >>> 46) =
          ExecFloat.Binary.ofNatBits (T.getD k 0).toNat) ∧
      |val qh - (a64T2 k : ℝ)| ≤ val qh / 2 ^ 7 ∧ OnGrid (val qh - (a64T2 k : ℝ)) ∧
      1 / 256 < (a64T2 k : ℝ) ∧ (a64T2 k : ℝ) ≤ 256 ∧ 129 / 32768 ≤ val qh ∧ val qh < 255 := by
  obtain ⟨hn, hs, hv⟩ := a64_word_pos fqh h0
  rw [F64.sp64_bits] at hb hb1
  set b := ExecFloat.Binary.toNatBits qh with hbd
  have hq0 : 129 / 32768 ≤ val qh := by
    rw [hv, ← wordAbs_wTay2']
    rcases (show b = wTay2 ∨ wTay2 < b by omega) with h | h
    · rw [h]
    · exact (wordAbs_lt (by unfold wTay2; norm_num) h).le
  have hq1 : val qh < 255 := by
    rw [hv, ← wordAbs_wX255]; exact wordAbs_lt (by omega) hb1
  have hT := a64TW_toNat qh hs
  rw [← hbd] at hT
  set T := (a64TW qh).toNat with hTd
  unfold wTay2 at hb
  have hb1' : b < 0x406fe00000000000 := hb1
  -- the index
  set J := T / 2 ^ 46 - wT02 / 2 ^ 46 with hJd
  have hJ1 : 1 ≤ J := by unfold wT02 at hJd; omega
  have hJ2 : J ≤ 1023 := by unfold wT02 at hJd; omega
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
  have htk : val (d64 T) = (a64T2 J : ℝ) := by rw [htv, hTJ, wordAbs_a64T2X J (by omega)]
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
  have ht1 : val (d64 T) ≤ 256 := by
    rw [htv, ← wordAbs_w256]
    exact (wordAbs_lt (by omega) (by unfold w256; omega)).le
  have ht0 : 1 / 256 < val (d64 T) := by
    rw [htv, ← wordAbs_wT02']; exact wordAbs_lt (by unfold wT02; norm_num) (by omega)
  rw [htk] at hdl hg ht0 ht1
  refine ⟨J, by omega, ftf, htk, fun Tb hTb => ?_, hdl, hg, ht0, ht1, hq0, hq1⟩
  have hidx : (((a64TW qh - BitVec.ofNat 64 wT02) >>> 46).setWidth 32).toNat % 1024 = J := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, ← hTd]
    unfold wT02 at hTJ hJd ⊢
    omega
  unfold a64Tab
  rw [hTb, hidx]

end Mathri.Atan
