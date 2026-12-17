/-
**The binary64 `log10p1_p0` is faithful** (`p0F_faithful`), with no axiom, with FMA or without:

* `|x| < 2^-60`: `RN(x·C1h)`; `x·C1h` is within `2^-56·|x|`, below `2^-54·|F|`, of `F` (`tiny_ok`);
* `|x| < 2^-30`: `RN(rh + tl)` of the series, within `2^-80·|F|` (`smallT_spec`);
* otherwise `RN(rh + tl)` of the main path, within `80·2^-69·|F|` (`mainT_spec`).

Each is faithful by `Mathri.F64.faithful`, as `ulp F ≥ 2^-53·|F|`.
-/
module

public import Mathri.Log10p1.F64.Main
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Log2 Mathri.Log1p FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A value within `2^-54·|F|` of `F` rounds faithfully. -/
theorem rn_faith' {v F : ℝ} (h : |v - F| ≤ |F| / 2 ^ 54) : |Model.roundAt fmt v - F| ≤ ulp F := by
  refine faithful (h.trans ?_)
  have := ulp_ge F
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  linarith only [this]

/-- **Tiny inputs**: `x·C1h` within `2^-54·|F|`. -/
theorem tiny_ok {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 60) :
    |x * ((7823553867474190 / 2 ^ 54 : ℚ) : ℝ) - l10p1 x| ≤ |l10p1 x| / 2 ^ 54 := by
  have hc := c_mem
  have c1 := c1_near
  push_cast at c1 ⊢
  rw [l10p1_eq']
  set c := 1 / Real.log 10
  have hC : |(7823553867474190 / 2 ^ 54 : ℝ) - c| ≤ 1 / 2 ^ 56 := by
    rw [abs_le] at c1 ⊢; constructor <;> linarith only [c1.1, c1.2]
  have hl := Mathri.Real.log_one_add_taylor (w := x) (by linarith only [hx]) 1
  simp only [Finset.sum_range_one] at hl
  norm_num at hl
  rw [← sq_abs] at hl
  set A := |x| with hA
  have hA0 : 0 ≤ A := abs_nonneg x
  have hT : A ^ 2 / (1 - A) ≤ A / 2 ^ 59 := by
    rw [div_le_iff₀ (by linarith only [hx])]; nlinarith only [hx, hA0]
  set L := Real.log (1 + x)
  have hLx : |L - x| ≤ A / 2 ^ 59 := hl.trans hT
  have hL : A - A / 2 ^ 59 ≤ |L| := by
    have := abs_sub_abs_le_abs_sub x L; rw [abs_sub_comm] at this; linarith only [this, hLx]
  have hc0 : 0 < c := by linarith only [hc.1]
  have e : x * (7823553867474190 / 2 ^ 54) - c * L =
      x * ((7823553867474190 / 2 ^ 54) - c) - c * (L - x) := by ring
  rw [e, abs_mul c, abs_of_pos hc0]
  have k1 := pm (le_refl A) hC
  have k2 := pm (show |c| ≤ 44 / 100 by rw [abs_of_pos hc0]; linarith only [hc.2]) hLx
  have k3 := abs_sub (x * ((7823553867474190 / 2 ^ 54) - c)) (c * (L - x))
  have k4 : c * (A - A / 2 ^ 59) ≤ c * |L| := mul_le_mul_of_nonneg_left hL hc0.le
  have k5 : 4342944819 / 10 ^ 10 * (A - A / 2 ^ 59) ≤ c * (A - A / 2 ^ 59) :=
    mul_le_mul_of_nonneg_right hc.1.le (by linarith only [hA0])
  linarith only [k1, k2, k3, k4, k5, hA0]

/-! ## The shell -/

private theorem bits_eq (x : Binary64) (c : ℕ) (hc : c < 2 ^ 64) :
    bits64 x = BitVec.ofNat 64 c ↔ ExecFloat.Binary.toNatBits x = c := by
  rw [← BitVec.toNat_inj, sp64_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem wa_60 : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
private theorem wa_30 : wordAbs 0x3e10000000000000 = 1 / 2 ^ 30 := by unfold wordAbs; norm_num
private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
private theorem wa_lt1 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num

/-- The model on the words. -/
theorem p0F_eq (nf : Bool) (W : L64Words) (x : Binary64) :
    p0F nf W x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 then x * d64 wC1h
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e10000000000000 then
        (smallT nf x).1 + (smallT nf x).2
      else if ExecFloat.Binary.toNatBits x < 0xbff0000000000000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 then
          (mainT nf W x).1 + (mainT nf W x).2
        else if ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 then x else d64 wNaN64
      else if ExecFloat.Binary.toNatBits x = 0xbff0000000000000 then d64 0xfff0000000000000
      else d64 wNaN64 := by
  unfold p0F
  simp only [sp64_absW, sp64_bits, bits_eq x 0x7ff0000000000000 (by norm_num),
    bits_eq x 0xbff0000000000000 (by norm_num)]

/-- Finite, `> -1`, from the words below `0xbff0…` and `∞`. -/
theorem dom_of_word {x : Binary64} (h1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000) :
    Fin64 x ∧ -1 + 1 / 2 ^ 53 ≤ val x := by
  have hx : Fin64 x := by
    show ExecFloat.Binary.isFinite x = true
    rw [fin_iff_word64]; have := toNatBits_lt64 x; omega
  refine ⟨hx, ?_⟩
  obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
  · linarith only [s0 k]
  · by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · have := sp64_abs_le_of hx (c := 2 ^ 52) (by norm_num) hs
      have hm : max (wordAbs (2 ^ 52)) (1 / 2 ^ 55) ≤ 1 / 2 := by
        unfold wordAbs; norm_num
      linarith only [(abs_le.1 (this.trans hm)).1]
    · have hle := sp64_le (a := ExecFloat.Binary.toNatBits x % 2 ^ 63) (c := 0x3fefffffffffffff)
        (by omega) (by omega)
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx (by omega)
      rw [wa_lt1, ← hv] at hle
      linarith only [(abs_le.1 hle).1]

/-- `(±0)·C1h = ±0`. -/
theorem zero_mulC {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) :
    x * d64 wC1h = x := by
  have hb := toNatBits_lt64 x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 := by omega
  rw [← ExecFloat.Binary.ofNatBits_toNatBits x]
  rcases this with e | e <;> rw [e] <;> decide +kernel

/-- The off-domain words of the shells. -/
def OffW (f : Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, ¬ (ExecFloat.Binary.toNatBits x < 0xbff0000000000000 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000) →
    f x = if ExecFloat.Binary.toNatBits x < 0xbff0000000000000 then
      (if ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 then x else d64 wNaN64)
    else if ExecFloat.Binary.toNatBits x = 0xbff0000000000000 then d64 0xfff0000000000000
    else d64 wNaN64

set_option maxRecDepth 8000 in
/-- The ends, for any model with these words. -/
theorem ends_of (f : Binary64 → Binary64) (hf : OffW f)
    (hz : ∀ x : Binary64, Fin64 x → val x = 0 → f x = x) : Log10p1Ends64 f := by
  refine ⟨?_, fun x h hi => ?_, ?_, hz⟩
  · rw [hf _ (by decide +kernel)]; rfl
  · have hne : ExecFloat.Binary.toNatBits x ≠ 0x7ff0000000000000 := by
      intro e; apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]; rfl
    have hb := toNatBits_lt64 x
    have hd : ¬ (ExecFloat.Binary.toNatBits x < 0xbff0000000000000 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000) := by
      rintro ⟨k1, k2⟩
      obtain ⟨f, g⟩ := dom_of_word k1 k2
      exact h ⟨f, by linarith only [g]⟩
    rw [hf x hd]
    by_cases k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true k1), ite_eq_right_of_eq_false _ _ (eq_false hne)]
      exact sp64_isNaN_nan
    · rw [ite_eq_right_of_eq_false _ _ (eq_false k1)]
      by_cases k3 : ExecFloat.Binary.toNatBits x = 0xbff0000000000000
      · exfalso
        have hx : Fin64 x := by
          show ExecFloat.Binary.isFinite x = true
          rw [fin_iff_word64, k3]; norm_num
        have hv : val x = -1 := by
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x, k3]
          have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
          exact_mod_cast this.2
        exact h ⟨hx, by rw [hv]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false k3)]
        exact sp64_isNaN_nan
  · rw [hf _ (by decide +kernel)]; rfl

set_option maxRecDepth 8000 in
/-- **`log10p1_p0` is faithful**, with no axiom. -/
theorem p0F_faithful (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) : Log10p1Spec64 (p0F nf W) 0 := by
  have hη := η_small
  obtain ⟨⟨f1h, v1h⟩, -⟩ := consts_spec
  refine ⟨fun x hx hx1 => ?_, ends_of _ (fun x hd => ?_) (fun x hx h0 => ?_)⟩
  · rw [zpow_zero, one_mul, p0F_eq]
    have hb := toNatBits_lt64 x
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      have k := ((word_cmp hx (by norm_num)).1 ht).le
      rw [wa_60] at k
      have hv : |val x * val (d64 wC1h)| ≤ 1 := by
        have := pm k (show |val (d64 wC1h)| ≤ 1 by
          rw [v1h, abs_le]; push_cast; constructor <;> norm_num)
        linarith only [this]
      obtain ⟨f, v⟩ := mul_ok hx f1h (hv.trans (by norm_num))
      refine ⟨f, ?_⟩
      rw [v]
      apply rn_faith'
      rw [v1h]
      exact tiny_ok k
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
    have k0 := word_ge hx (by norm_num) ht
    rw [wa_60] at k0
    by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e10000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      have k1 := (word_cmp hx (by norm_num)).1 hs
      rw [wa_30] at k1
      obtain ⟨f1, f2, e, -⟩ := smallT_spec nf hx (le_trans (by norm_num) k0) k1.le
      have hF : |l10p1 (val x)| ≤ 1 := by
        rw [l10p1_eq', abs_mul]
        have hc := c_mem
        have := log1p_ge (x := val x) (by linarith only [k1])
        have hl := Mathri.Real.log_one_add_taylor (w := val x) (by linarith only [k1]) 0
        simp only [Finset.sum_range_zero, sub_zero, zero_add, pow_one] at hl
        have hk : |val x| / (1 - |val x|) ≤ 1 := by
          rw [div_le_iff₀ (by linarith only [k1])]; linarith only [k1]
        rw [abs_of_pos (by linarith only [hc.1])]
        nlinarith only [hl.trans hk, hc.2, abs_nonneg (Real.log (1 + val x))]
      have fs : Fin64 ((smallT nf x).1 + (smallT nf x).2) := add_fin f1 f2 (by
        have := abs_sub_abs_le_abs_sub (val (smallT nf x).1 + val (smallT nf x).2) (l10p1 (val x))
        have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
        nlinarith only [this, ‹|_| - |_| ≤ _›, e, hF, abs_nonneg (l10p1 (val x))])
      refine ⟨fs, ?_⟩
      rw [add_val fs]
      apply rn_faith'
      exact e.trans (by have := abs_nonneg (l10p1 (val x)); linarith only [this])
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      have k1 := word_ge hx (by norm_num) hs
      rw [wa_30] at k1
      obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
      have k2 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
        by_contra k
        have hneg := s1 (by omega)
        have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) (by omega)
        rw [wa_one, abs_of_nonpos hneg] at this
        linarith only [this, hx1]
      have k3 := sp64_fin_lt hx
      rw [ite_eq_left_of_eq_true _ _ (eq_true k2),
        ite_eq_left_of_eq_true _ _ (eq_true (show ExecFloat.Binary.toNatBits x % 2 ^ 63 <
          0x7ff0000000000000 by omega))]
      obtain ⟨-, g⟩ := dom_of_word k2 (by omega)
      obtain ⟨f1, f2, e, -, -, hF⟩ := mainT_spec nf hI hx g k1 (by omega)
      have fs : Fin64 ((mainT nf W x).1 + (mainT nf W x).2) := add_fin f1 f2 (by
        have := abs_sub_abs_le_abs_sub (val (mainT nf W x).1 + val (mainT nf W x).2) (l10p1 (val x))
        have : (400 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
        nlinarith only [this, ‹|_| - |_| ≤ _›, e, hF, abs_nonneg (l10p1 (val x))])
      refine ⟨fs, ?_⟩
      rw [add_val fs]
      apply rn_faith'
      exact e.trans (by have := abs_nonneg (l10p1 (val x)); nlinarith only [this])
  · have hb := toNatBits_lt64 x
    rw [p0F_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    by_cases k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000
    · have k2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := fun k => hd ⟨k1, k⟩
      simp only [k1, k2, ↓reduceIte]
    · simp only [k1, ↓reduceIte]
  · have := sp64_zero hx h0
    rw [p0F_eq, this]
    simp only [show (0 : ℕ) < 0x3c30000000000000 by norm_num, ↓reduceIte]
    exact zero_mulC this

end Mathri.Log10p1
