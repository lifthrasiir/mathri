/-
The binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN` (`Mathri.Asinh.ahAsinhF` and the like)
against their promises, from their fast paths: the tests of the fast paths read off the word
(`2^-12 ≤ |x| < ∞`, `1 < x < ∞`, `2^-12 ≤ |x| < 1`); every other input, zeros, NaN, infinities
and the inputs off the domains included, goes to a fallback within `1` ulp that keeps the ends.
-/
module

public import Mathri.Asinh.F32.Pn.Fn
public import Mathri.Asinh.Spec
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## Words -/

theorem ah_wa_tiny : Mathri.F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by
  unfold Mathri.F32.wordAbs32; norm_num
theorem ah_wa_big : Mathri.F32.wordAbs32 0x45800000 = 2 ^ 12 := by
  unfold Mathri.F32.wordAbs32; norm_num
private theorem ah_wa_one1 : Mathri.F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by
  unfold Mathri.F32.wordAbs32; norm_num
private theorem ah_wa_lt1 : Mathri.F32.wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by
  unfold Mathri.F32.wordAbs32; norm_num
theorem ah_wa_q : Mathri.F32.wordAbs32 0x3e800000 = 1 / 4 := by
  unfold Mathri.F32.wordAbs32; norm_num
theorem ah_wa_q64 : Mathri.F32.wordAbs32 0x3c800000 = 1 / 64 := by
  unfold Mathri.F32.wordAbs32; norm_num
theorem ah_wa_54 : Mathri.F32.wordAbs32 0x3fa00000 = 5 / 4 := by
  unfold Mathri.F32.wordAbs32; norm_num
theorem ah_wa_164 : Mathri.F32.wordAbs32 0x3f820000 = 1 + 1 / 64 := by
  unfold Mathri.F32.wordAbs32; norm_num

theorem ah_word_ge {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : Mathri.F32.wordAbs32 c ≤ |val x| := by
  obtain ⟨-, h2, h3⟩ := word_cmp32 hx hc
  rcases h.lt_or_eq with h | h
  · exact (h3 h).le
  · exact (h2 h.symm).ge

private theorem ah_word_le {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c) : |val x| ≤ Mathri.F32.wordAbs32 c := by
  obtain ⟨h1, h2, -⟩ := word_cmp32 hx hc
  rcases h.lt_or_eq with h | h
  · exact (h1 h).le
  · exact (h2 h).le

theorem ah_word_lt {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < c) : |val x| < Mathri.F32.wordAbs32 c :=
  (word_cmp32 hx hc).1 h

theorem ah_fin_of_word {x : Binary32}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) : Fin32 x :=
  (fin_iff_word x).2 (by have := bits32_lt x; omega)

theorem ah_abs_word (x : Binary32) :
    (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffff#32).toNat) : Binary32) = ExecFloat.Binary.abs x := by
  rw [show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from (toNatBits_abs x).symm,
    ExecFloat.Binary.ofNatBits_toNatBits]

theorem ah_ax_eq (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ (bits32_lt x)

/-- The word of a finite `v ≥ 1/2`: what the kernel needs. -/
theorem ah_ker_bits {v : Binary32} (hv : Fin32 v) (h : 1 / 2 ^ 126 ≤ val v) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits v ∧ ExecFloat.Binary.toNatBits v < 0x7f800000 := by
  have hs := F32.val_word_sign v hv
  have hf := (fin_iff_word v).1 hv
  have hb := bits32_lt v
  have h0 : 0 < val v := lt_of_lt_of_le (by norm_num) h
  have hpos : ExecFloat.Binary.toNatBits v < 2 ^ 31 := by
    by_contra hc
    have := hs.2.1 (by omega)
    linarith only [this, h0]
  have hm : ExecFloat.Binary.toNatBits v % 2 ^ 31 = ExecFloat.Binary.toNatBits v :=
    Nat.mod_eq_of_lt hpos
  refine ⟨?_, by omega⟩
  by_contra hc
  have := (word_cmp32 hv (c := 2 ^ 23) le_rfl).1 (by rw [hm]; omega)
  have e : Mathri.F32.wordAbs32 (2 ^ 23) = 1 / 2 ^ 126 := by
    unfold Mathri.F32.wordAbs32; norm_num
  rw [e, abs_of_pos h0] at this
  linarith only [this, h]

private theorem ah_slow_le {f F : ℝ} {N : ℤ} (hN : 0 ≤ N) (h : |f - F| ≤ 2 ^ (0 : ℤ) * ulp F) :
    |f - F| ≤ 2 ^ N * ulp F := by
  have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge F)
  exact h.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hN) hu)

/-! ## `asinhf` -/

theorem ah_asinh_cond {x : Binary32} (h : ahAsinhCond x) :
    0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  unfold ahAsinhCond at h
  rw [BitVec.toNat_sub, ah_ax_eq] at h
  have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 31 by norm_num)
  simp only [BitVec.toNat_ofNat] at h
  omega

/-- **`asinhf_pN`** from its fast path. -/
theorem ah_asinh_wrap {fast slow : Binary32 → Binary32} {N : ℤ} (hN : 0 ≤ N)
    (hf : ∀ x, ahAsinhCond x → Fin32 (fast x) ∧
      |val (fast x) - Real.arsinh (val x)| ≤ 2 ^ N * ulp (Real.arsinh (val x)))
    (hs : AsinhSpec32 slow 0) :
    AsinhSpec32 (fun x => if ahAsinhCond x then fast x else slow x) N := by
  obtain ⟨hs1, hinf, hninf, hnan, hz⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ val x ≠ 0) →
      (if ahAsinhCond x then fast x else slow x) = slow x := by
    intro x hx
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨hw1, hw2⟩ := ah_asinh_cond h
    have f := ah_fin_of_word hw2
    exact ⟨f, (F32.val_word_sign x f).2.2.1 (by omega)⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · by_cases hc : ahAsinhCond x
    · simp only [hc, ↓reduceIte]; exact hf x hc
    · simp only [hc, ↓reduceIte]
      obtain ⟨f, hb⟩ := hs1 x hx
      exact ⟨f, ah_slow_le hN hb⟩
  · simp only []; rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · simp only []; rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf
  · simp only []
    rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · simp only []; rw [hslow x (fun hc => hc.2 h)]; exact hz x hx h

/-! ## `acoshf` -/

theorem ah_acosh_cond {x : Binary32} (h : ahAcoshCond x) :
    0x3f800001 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  unfold ahAcoshCond at h
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat (ExecFloat.Binary.toNatBits x),
    Nat.mod_eq_of_lt (bits32_lt x)] at h
  have := bits32_lt x
  simp only [BitVec.toNat_ofNat] at h
  omega

theorem ah_acosh_val {x : Binary32} (h : ahAcoshCond x) :
    Fin32 x ∧ 1 + 1 / 2 ^ 23 ≤ val x := by
  obtain ⟨hw1, hw2⟩ := ah_acosh_cond h
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hx := ah_fin_of_word (x := x) (by rw [hm]; exact hw2)
  have h0 := (F32.val_word_sign x hx).1 (by omega)
  have := ah_wa_one1 ▸ ah_word_ge hx (c := 0x3f800001) (by norm_num) (by rw [hm]; exact hw1)
  rw [abs_of_nonneg h0] at this
  exact ⟨hx, this⟩

/-- **`acoshf_pN`** from its fast path. -/
theorem ah_acosh_wrap {fast slow : Binary32 → Binary32} {N : ℤ} (hN : 0 ≤ N)
    (hf : ∀ x, ahAcoshCond x → Fin32 (fast x) ∧
      |val (fast x) - Real.arcosh (val x)| ≤ 2 ^ N * ulp (Real.arcosh (val x)))
    (hs : AcoshSpec32 slow 0) :
    AcoshSpec32 (fun x => if ahAcoshCond x then fast x else slow x) N := by
  obtain ⟨hs1, hinf, hdom⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ 1 ≤ val x) →
      (if ahAcoshCond x then fast x else slow x) = slow x := by
    intro x hx
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨f, h1⟩ := ah_acosh_val h
    exact ⟨f, by linarith only [h1]⟩
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hc : ahAcoshCond x
    · simp only [hc, ↓reduceIte]; exact hf x hc
    · simp only [hc, ↓reduceIte]
      obtain ⟨f, hb⟩ := hs1 x hx h1
      exact ⟨f, ah_slow_le hN hb⟩
  · simp only []; rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · simp only []; rw [hslow x hx]; exact hdom x hx hi

/-! ## `atanhf` -/

private theorem ah_atanh_cond {x : Binary32} (h : ahAtanhCond x) :
    0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f7fffff := by
  unfold ahAtanhCond at h
  rw [BitVec.toNat_sub, ah_ax_eq] at h
  have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 31 by norm_num)
  simp only [BitVec.toNat_ofNat] at h
  omega

theorem ah_atanh_val {x : Binary32} (h : ahAtanhCond x) :
    Fin32 x ∧ 1 / 2 ^ 12 ≤ |val x| ∧ |val x| ≤ 1 - 1 / 2 ^ 24 := by
  obtain ⟨hw1, hw2⟩ := ah_atanh_cond h
  have hx := ah_fin_of_word (x := x) (by omega)
  exact ⟨hx, ah_wa_tiny ▸ ah_word_ge hx (by norm_num) hw1,
    ah_wa_lt1 ▸ ah_word_le hx (by norm_num) hw2⟩

/-- **`atanhf_pN`** from its fast path. -/
theorem ah_atanh_wrap {fast slow : Binary32 → Binary32} {N : ℤ} (hN : 0 ≤ N)
    (hf : ∀ x, ahAtanhCond x → Fin32 (fast x) ∧
      |val (fast x) - Real.artanh (val x)| ≤ 2 ^ N * ulp (Real.artanh (val x)))
    (hs : AtanhSpec32 slow 0) :
    AtanhSpec32 (fun x => if ahAtanhCond x then fast x else slow x) N := by
  obtain ⟨hs1, hp1, hm1, hdom, hnan, hz⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 1 ∧ val x ≠ 0) →
      (if ahAtanhCond x then fast x else slow x) = slow x := by
    intro x hx
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨f, h1, h2⟩ := ah_atanh_val h
    refine ⟨f, by linarith only [h2], fun h0 => ?_⟩
    rw [h0, abs_zero] at h1; linarith only [h1]
  obtain ⟨fp, vp⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  obtain ⟨fn, vn⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · by_cases hc : ahAtanhCond x
    · simp only [hc, ↓reduceIte]; exact hf x hc
    · simp only [hc, ↓reduceIte]
      obtain ⟨f, hb⟩ := hs1 x hx h1
      exact ⟨f, ah_slow_le hN hb⟩
  · simp only []; rw [hslow _ (fun hc => by rw [vp] at hc; norm_num at hc)]; exact hp1
  · simp only []; rw [hslow _ (fun hc => by rw [vn] at hc; norm_num at hc)]; exact hm1
  · simp only []; rw [hslow x (fun hc => hx ⟨hc.1, hc.2.1.le⟩)]; exact hdom x hx
  · simp only []
    rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · simp only []; rw [hslow x (fun hc => hc.2.2 h)]; exact hz x hx h

end Mathri.Asinh
