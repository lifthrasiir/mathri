/-
The general case of the binary64 `atan2_in` encloses `atan2` strictly (`a2GenIn_enclX`, used by
`Mathri.Atan2.atan2GIn_spec` in `IN/Spec.lean`; axiom `Mathri.TMD.atan2_in_tmd`). With
`Mathri.Atan2.a2Gen_cases`, the magnitude `G = a2G xpos inv (arctan Q)` comes one of three ways:

* the tiny branch, `Q ≤ 2^-55`, `x > 0`, `|y| < |x|`: `a2TinyIn_spec` (no axiom);
* the clamps, `Q ≤ 2^-55` otherwise: `[w, w⁺]` around `π/2 ± t`, `π - t` (`a2Clamp_enclX`);
* the tail, `Q > 2^-55`: the selection between the fast path and the accurate path's truncation
  (`Mathri.Atan.arc64InSel_encl`), strict by the axiom (`a2TailIn_enclX` in `IN/TailSpec.lean`).

Also the word lemmas of the shell: the sign of `y` negates and swaps the ends (`enclX_neg64`).
-/
module

public import Mathri.Atan2.F64.IN.Fn
public import Mathri.Atan2.Spec
import Mathri.Atan2.F64.Spec
import Mathri.Atan2.F64.IN.TinyGrid
import Mathri.Atan2.F64.CR.TinyRound
import Mathri.Atan.F64.SpecWord
import Mathri.F64.EndsX
import Mathri.F64.EndsS
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Real.PiBounds
public import Mathri.Atan2.F64.IN.TailSpec

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Atan (A64CRWords A64K2OK wPI2h wPIh arc64InSel)

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- A finite positive value has a clear sign bit. -/
private theorem bits_lt_of_pos {z : Binary64} (fz : Fin64 z) (h : 0 < val z) :
    ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
  obtain ⟨-, s1, -, -⟩ := val_word_sign z fz
  by_contra hc; push Not at hc
  linarith only [s1 hc, h]

/-- **The ends of a positive value** have clear sign bits. -/
theorem ends_words {lo hi : Binary64} {v : ℝ} (h : EnclX lo hi v) (hv : 0 < v) :
    ExecFloat.Binary.toNatBits lo < 2 ^ 63 ∧ ExecFloat.Binary.toNatBits hi < 2 ^ 63 := by
  obtain ⟨⟨hl, hh, gap⟩, -, hz, -⟩ := h
  obtain ⟨f0, v0⟩ := sp64_zero64
  have hg : GtR hi (val (d64 wZero64)) := by
    rw [v0]
    rcases hh with e | ⟨fh, hhv⟩
    · exact .inl e
    · exact .inr ⟨fh, by linarith only [hhv, hv]⟩
  constructor
  · rcases hl with e | ⟨fl, hlv⟩
    · exact absurd (gap _ f0 (.inl e) hg) id
    · rcases lt_trichotomy (val lo) 0 with hn | h0 | hp
      · exact absurd (gap _ f0 (.inr ⟨fl, by rw [v0]; exact hn⟩) hg) id
      · have := hz hv fl h0
        unfold signBit at this
        simpa using this
      · exact bits_lt_of_pos fl hp
  · rcases hh with e | ⟨fh, hhv⟩
    · rw [e]
      show ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) < _
      rw [toNatBits_ofNatBits_lt _ (by norm_num)]; norm_num
    · exact bits_lt_of_pos fh (by linarith only [hhv, hv])

/-- **The ends of `-v`** for `v > 0`: the words with the sign bit, swapped. -/
theorem enclX_neg64 {a b : ℕ} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) {v : ℝ}
    (h : EnclX (d64 a) (d64 b) v) (hv : 0 < v) :
    EnclX (d64 (b + 2 ^ 63)) (d64 (a + 2 ^ 63)) (-v) := by
  obtain ⟨he, hs, -, -⟩ := h
  refine ⟨encl_neg_word ha hb (by rwa [neg_neg]), fun hne z fz e => ?_,
    fun h => absurd h (by linarith only [h, hv]), fun _ _ _ => ?_⟩
  · refine hs (fun e' => hne ?_) (-z) (neg_fin fz) (by rw [val_neg fz, e, neg_neg])
    have := congrArg ExecFloat.Binary.toNatBits e'
    rw [toNatBits_ofNatBits_lt _ (by omega), toNatBits_ofNatBits_lt _ (by omega)] at this
    rw [this]
  · unfold signBit
    rw [toNatBits_ofNatBits_lt _ (by omega)]
    simp

/-- Setting the sign bit of a word with a clear one adds `2^63`. -/
private theorem or_sign_toNat {z : Binary64} (h : ExecFloat.Binary.toNatBits z < 2 ^ 63) :
    (bits64 z ||| 0x8000000000000000#64).toNat = ExecFloat.Binary.toNatBits z + 2 ^ 63 := by
  rw [BitVec.toNat_or, sp64_bits, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  exact Nat.or_two_pow_eq_add_of_lt h

/-- `a2Neg` on ends with clear sign bits. -/
theorem a2Neg_eq {m : Binary64 × Binary64} (h1 : ExecFloat.Binary.toNatBits m.1 < 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits m.2 < 2 ^ 63) :
    a2Neg m = (d64 (ExecFloat.Binary.toNatBits m.2 + 2 ^ 63),
      d64 (ExecFloat.Binary.toNatBits m.1 + 2 ^ 63)) := by
  unfold a2Neg
  rw [or_sign_toNat h1, or_sign_toNat h2]

/-- `[w, w⁺]` as words. -/
theorem a2Up_eq (w : ℕ) (hw : w + 1 < 2 ^ 64) : a2Up (d64 w) = (d64 w, d64 (w + 1)) := by
  unfold a2Up
  congr 2
  rw [BitVec.toNat_add, sp64_bits, toNatBits_ofNatBits_lt _ (by omega),
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hw]

/-! ## The clamps -/

private theorem sp64_PI2h1 : val (d64 (wPI2h + 1)) = 7074237752028441 / 2 ^ 52 := by
  rw [w64_val_normal (by unfold wPI2h; norm_num) (by unfold wPI2h; norm_num)]
  unfold wordAbs wPI2h; norm_num

private theorem sp64_PIh1 : val (d64 (wPIh + 1)) = 7074237752028441 / 2 ^ 51 := by
  rw [w64_val_normal (by unfold wPIh; norm_num) (by unfold wPIh; norm_num)]
  unfold wordAbs wPIh; norm_num

/-- **The clamps enclose strictly**: `[w, w⁺]` around `π/2 - t`, `π/2 + t`, `π - t` for
`0 < t ≤ 2^-55`. -/
private theorem a2Clamp_enclX (xpos inv : Bool) (himp : xpos = true → inv = true) {t : ℝ}
    (h0 : 0 < t) (h1 : t ≤ 1 / 2 ^ 55) :
    EnclX (a2Up (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh)).1
      (a2Up (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh)).2 (a2G xpos inv t) := by
  obtain ⟨p1, p2⟩ := Mathri.Real.pi_mem96
  have e2 := Mathri.Atan.sp64_PI2h.2
  have e1 := Mathri.Atan.sp64_PIh.2
  have e2' := sp64_PI2h1
  have e1' := sp64_PIh1
  have w2 : wPI2h + 1 < 0x7ff0000000000000 := by unfold wPI2h; norm_num
  have w1 : wPIh + 1 < 0x7ff0000000000000 := by unfold wPIh; norm_num
  cases xpos <;> cases inv <;> simp only [a2G, Bool.false_eq_true, ite_true, ite_false]
  · rw [a2Up_eq _ (by omega)]
    exact encl_adj w1 (by rw [e1]; linarith only [p1, h1]) (by rw [e1']; linarith only [p2, h0])
  · rw [a2Up_eq _ (by omega)]
    exact encl_adj w2 (by rw [e2]; linarith only [p1, h0]) (by rw [e2']; linarith only [p2, h1])
  · exact absurd (himp rfl) (by decide)
  · rw [a2Up_eq _ (by omega)]
    exact encl_adj w2 (by rw [e2]; linarith only [p1, h1]) (by rw [e2']; linarith only [p2, h0])

/-- **The general case of `atan2_in`** on finite nonzero `x`, `y`: strict ends around the
magnitude `a2F`. -/
theorem a2GenIn_enclX {W : A64CRWords} (hK : A64K2OK W)
    {acc : Binary64 → Binary64 → Bool → Bool → Binary64} (hacc : A2AccInSpec acc)
    {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    EnclX (a2GenIn fm W acc (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)).1
      (a2GenIn fm W acc (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64)).2 (a2F (val y) (val x)) := by
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, hQm, hF, hout⟩ :=
    a2Gen_cases a2Up a2TinyIn (a2TailIn fm W acc) hy hx hy0 hx0
  have hT := tmdIn_G64 hy hx hy0 hx0
  unfold a2GenIn
  rw [hF] at hT ⊢
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 < val a / val b := div_pos ha hb
  rcases hout with ⟨rfl, rfl, hQ, hb967, hr⟩ | ⟨himp, hQ, hr⟩ |
      ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
  · rw [hr]
    have hb1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val b :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hb967
    simpa only [a2G, ite_true, Bool.false_eq_true, ite_false] using
      a2TinyIn_spec fa fb ha hb1022 (hQ.trans (by norm_num))
  · rw [hr]
    exact a2Clamp_enclX xpos inv himp (Real.arctan_pos.2 hQ0)
      ((Real.arctan_le_self hQ0.le).trans hQ)
  · rw [hr, ← hq]
    rw [← hq] at hT
    have hG0 : 0 ≤ a2G xpos inv (Real.arctan (val A / val B)) := by
      rw [hq, ← hF]; exact a2F_nonneg _ _
    refine a2TailIn_enclX hK hacc fA fB hB1 hB2 hAB hQ xpos inv fun z fz => ?_
    rw [abs_of_nonneg hG0]
    exact hT (by rw [← hQm, ← hq]; exact hQ.le) z fz

end Mathri.Atan2
