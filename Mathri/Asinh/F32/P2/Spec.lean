/-
The binary32 `asinhf_p2`, `acoshf_p2` and `atanhf_p2` (`Mathri.Asinh.F32.P2.Fn`) against their
promises: within `2^2` ulp, with no axiom.

On the inputs of the fast paths (read off the word: `2^-12 ≤ |x| < ∞`, `1 < x < ∞`,
`2^-12 ≤ |x| ≤ 1 - 2^-22`) the kernel and the argument are within `4·2^-24` of the function,
relatively (`Mathri.Asinh.a2_combine`), hence `2^2` ulp. Every other input, zeros, NaN, infinities
and the inputs off the domains included, goes to the fallback, which keeps the ends and is within
`1` ulp.
-/
module

public import Mathri.Asinh.F32.P2.Fn
public import Mathri.Asinh.Spec
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.Asinh.F32.P2.Ops
import Mathri.Asinh.F32.P2.Kernel
import Mathri.Asinh.F32.P2.Arg
import Mathri.Asinh.F32.P2.ArgAsinh
import Mathri.Asinh.F32.P2.ArgAcosh
import Mathri.Asinh.F32.P2.ArgAtanh

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words -/

private theorem wa_tiny : Mathri.F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by
  unfold Mathri.F32.wordAbs32; norm_num
private theorem wa_big : Mathri.F32.wordAbs32 0x45800000 = 2 ^ 12 := by
  unfold Mathri.F32.wordAbs32; norm_num
private theorem wa_one1 : Mathri.F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by
  unfold Mathri.F32.wordAbs32; norm_num
private theorem wa_lt1 : Mathri.F32.wordAbs32 0x3f7ffffc = 1 - 1 / 2 ^ 22 := by
  unfold Mathri.F32.wordAbs32; norm_num

private theorem word_ge {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : Mathri.F32.wordAbs32 c ≤ |val x| := by
  obtain ⟨-, h2, h3⟩ := word_cmp32 hx hc
  rcases h.lt_or_eq with h | h
  · exact (h3 h).le
  · exact (h2 h.symm).ge

private theorem word_le {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c) : |val x| ≤ Mathri.F32.wordAbs32 c := by
  obtain ⟨h1, h2, -⟩ := word_cmp32 hx hc
  rcases h.lt_or_eq with h | h
  · exact (h1 h).le
  · exact (h2 h).le

private theorem fin_of_word {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000) :
    Fin32 x := (fin_iff_word x).2 (by have := bits32_lt x; omega)

private theorem abs_word (x : Binary32) :
    (ExecFloat.Binary.ofNatBits ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&&
      0x7fffffff#32).toNat) : Binary32) = ExecFloat.Binary.abs x := by
  rw [show (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) from (toNatBits_abs x).symm,
    ExecFloat.Binary.ofNatBits_toNatBits]

private theorem ax_eq (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 31 := word_abs_toNat _ (bits32_lt x)

private theorem val_ne_zero {x : Binary32} (hx : Fin32 x)
    (h : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : val x ≠ 0 :=
  (F32.val_word_sign x hx).2.2.1 (by omega)

/-! ## `asinhf` -/

private theorem asinh_cond {x : Binary32} (h : a2AsinhCond x) :
    0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
  unfold a2AsinhCond at h
  rw [BitVec.toNat_sub, ax_eq] at h
  have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 31 by norm_num)
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem slow_le {f F : ℝ} (h : |f - F| ≤ 2 ^ (0 : ℤ) * ulp F) :
    |f - F| ≤ 2 ^ (2 : ℤ) * ulp F := by
  have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge F)
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) hu)

set_option maxHeartbeats 1000000 in
private theorem asinh_fast {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {x : Binary32} (hc : a2AsinhCond x) :
    Fin32 (a2AsinhFast P x) ∧
      |val (a2AsinhFast P x) - Real.arsinh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.arsinh (val x)) := by
  obtain ⟨hw1, hw2⟩ := asinh_cond hc
  have hx := fin_of_word hw2
  have fa := abs_fin hx
  have va := val_abs hx
  have hA1 : 1 / 2 ^ 12 ≤ |val x| := wa_tiny ▸ word_ge hx (by norm_num) hw1
  have hF0 : 0 ≤ Real.arsinh |val x| := Real.arsinh_nonneg_iff.2 (abs_nonneg _)
  unfold a2AsinhFast
  simp only []
  rw [abs_word, ax_eq]
  by_cases hsm : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x45800000#32).toNat
  · simp only [decide_eq_true_eq, hsm, ↓reduceIte]
    have hA2 : |val x| ≤ 2 ^ 12 :=
      wa_big ▸ ((word_cmp32 hx (c := 0x45800000) (by norm_num)).1 hsm).le
    rw [← va] at hA1 hA2
    obtain ⟨fu, hu1, hu2, harg⟩ := a2_asinh_arg fa hA1 hA2
    obtain ⟨fk, hk⟩ := a2_one_plus hI fu hu1 (by linarith only [hu2])
    rw [va] at harg
    exact a2_odd Real.arsinh_neg hx fk hF0 (a2_combine hF0 hk harg (by norm_num))
  · simp only [decide_eq_true_eq, hsm, ↓reduceIte]
    have hA2 : 2 ^ 12 ≤ |val x| := wa_big ▸ word_ge hx (by norm_num) (by
      rw [show (0x45800000#32).toNat = 0x45800000 from rfl] at hsm; omega)
    rw [← va] at hA2
    obtain ⟨fk, hk⟩ := a2_big hI fa hA2
    obtain ⟨hb, -⟩ := a2_asinh_big_real hA2
    rw [va] at hk hb
    exact a2_odd Real.arsinh_neg hx fk hF0 (a2_combine hF0 hk hb (by norm_num))

/-- **`asinhf_p2`**: within `2^2` ulp, from a fallback within `1` ulp that keeps the ends. -/
theorem a2AsinhF_spec {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : AsinhSpec32 slow 0) : AsinhSpec32 (a2AsinhF P slow) 2 := by
  obtain ⟨hs1, hinf, hninf, hnan, hz⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ val x ≠ 0) → a2AsinhF P slow x = slow x := by
    intro x hx
    unfold a2AsinhF
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨hw1, hw2⟩ := asinh_cond h
    exact ⟨fin_of_word hw2, val_ne_zero (fin_of_word hw2) hw1⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · by_cases hc : a2AsinhCond x
    · have hq : a2AsinhF P slow x = a2AsinhFast P x := by unfold a2AsinhF; exact (ite_eq_left_iff.2 (fun h => absurd hc h))
      rw [hq]; exact asinh_fast hI hc
    · have hq : a2AsinhF P slow x = slow x := by unfold a2AsinhF; exact (ite_eq_right_iff.2 (fun h => absurd h hc))
      rw [hq]
      obtain ⟨hf, hb⟩ := hs1 x hx
      exact ⟨hf, slow_le hb⟩
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf32 (fun hc => absurd hc.1 (by decide))]; exact hninf
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow x (fun hc => hc.2 h)]
    exact hz x hx h

/-! ## `acoshf` -/

private theorem acosh_cond {x : Binary32} (h : a2AcoshCond x) :
    0x3f800001 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7f800000 := by
  unfold a2AcoshCond at h
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat (ExecFloat.Binary.toNatBits x),
    Nat.mod_eq_of_lt (bits32_lt x)] at h
  have := bits32_lt x
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem acosh_val {x : Binary32} (h : a2AcoshCond x) :
    Fin32 x ∧ 1 + 1 / 2 ^ 23 ≤ val x := by
  obtain ⟨hw1, hw2⟩ := acosh_cond h
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hx := fin_of_word (x := x) (by rw [hm]; exact hw2)
  have h0 := (F32.val_word_sign x hx).1 (by omega)
  have := wa_one1 ▸ word_ge hx (c := 0x3f800001) (by norm_num) (by rw [hm]; exact hw1)
  rw [abs_of_nonneg h0] at this
  exact ⟨hx, this⟩

set_option maxHeartbeats 1000000 in
private theorem acosh_fast {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {x : Binary32} (hc : a2AcoshCond x) :
    Fin32 (a2AcoshFast P x) ∧
      |val (a2AcoshFast P x) - Real.arcosh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.arcosh (val x)) := by
  obtain ⟨hw1, hw2⟩ := acosh_cond hc
  obtain ⟨hx, hX1⟩ := acosh_val hc
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hX0 : 0 ≤ val x := by linarith only [hX1]
  unfold a2AcoshFast
  simp only []
  rw [BitVec.toNat_ofNat (ExecFloat.Binary.toNatBits x), Nat.mod_eq_of_lt (bits32_lt x)]
  suffices h : ∀ r : Binary32, Fin32 r → |val r - Real.arcosh (val x)| ≤
      4 * (1 / 2 ^ 24) * Real.arcosh (val x) → Fin32 r ∧
        |val r - Real.arcosh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.arcosh (val x)) by
    by_cases hsm : ExecFloat.Binary.toNatBits x < (0x45800000#32).toNat
    · simp only [decide_eq_true_eq, hsm, ↓reduceIte]
      have hX2 : val x ≤ 2 ^ 12 := by
        have := wa_big ▸ ((word_cmp32 hx (c := 0x45800000) (by norm_num)).1 (by rw [hm]; exact hsm))
        rw [abs_of_nonneg hX0] at this; exact this.le
      obtain ⟨fk, hk⟩ := a2_acosh_small hI hx (by linarith only [hX1]) hX2
      exact h _ fk hk
    · simp only [decide_eq_true_eq, hsm, ↓reduceIte]
      have hX2 : 2 ^ 12 ≤ val x := by
        have := wa_big ▸ word_ge hx (c := 0x45800000) (by norm_num) (by
          rw [hm, show (0x45800000#32).toNat = 0x45800000 from rfl] at *; omega)
        rwa [abs_of_nonneg hX0] at this
      obtain ⟨fk, hk⟩ := a2_big hI hx hX2
      obtain ⟨hb, hF0⟩ := a2_acosh_big_real hX2
      exact h _ fk (a2_combine hF0 hk hb (by norm_num))
  intro r fr hr
  have hF0 : 0 ≤ Real.arcosh (val x) := by
    rw [Real.arcosh]; exact Real.log_nonneg (by
      have := Real.sqrt_nonneg (val x ^ 2 - 1); linarith only [this, hX1])
  exact ⟨fr, a2_ulp (by rwa [abs_of_nonneg hF0])⟩

/-- **`acoshf_p2`**: within `2^2` ulp, from a fallback within `1` ulp that keeps the ends. -/
theorem a2AcoshF_spec {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : AcoshSpec32 slow 0) : AcoshSpec32 (a2AcoshF P slow) 2 := by
  obtain ⟨hs1, hinf, hdom⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ 1 ≤ val x) → a2AcoshF P slow x = slow x := by
    intro x hx
    unfold a2AcoshF
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨f, h1⟩ := acosh_val h
    exact ⟨f, by linarith only [h1]⟩
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hc : a2AcoshCond x
    · have hq : a2AcoshF P slow x = a2AcoshFast P x := by unfold a2AcoshF; exact (ite_eq_left_iff.2 (fun h => absurd hc h))
      rw [hq]; exact acosh_fast hI hc
    · have hq : a2AcoshF P slow x = slow x := by unfold a2AcoshF; exact (ite_eq_right_iff.2 (fun h => absurd h hc))
      rw [hq]
      obtain ⟨hf, hb⟩ := hs1 x hx h1
      exact ⟨hf, slow_le hb⟩
  · rw [hslow inf32 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow x hx]; exact hdom x hx hi

/-! ## `atanhf` -/

private theorem atanh_cond {x : Binary32} (h : a2AtanhCond x) :
    0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f7ffffc := by
  unfold a2AtanhCond at h
  rw [BitVec.toNat_sub, ax_eq] at h
  have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 31 by norm_num)
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem atanh_val {x : Binary32} (h : a2AtanhCond x) :
    Fin32 x ∧ 1 / 2 ^ 12 ≤ |val x| ∧ |val x| ≤ 1 - 1 / 2 ^ 22 := by
  obtain ⟨hw1, hw2⟩ := atanh_cond h
  have hx := fin_of_word (x := x) (by omega)
  exact ⟨hx, wa_tiny ▸ word_ge hx (by norm_num) hw1, wa_lt1 ▸ word_le hx (by norm_num) hw2⟩

set_option maxHeartbeats 1000000 in
private theorem atanh_fast {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {x : Binary32} (hc : a2AtanhCond x) :
    Fin32 (a2AtanhFast P x) ∧
      |val (a2AtanhFast P x) - Real.artanh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.artanh (val x)) := by
  obtain ⟨hx, hA1, hA2⟩ := atanh_val hc
  have fa := abs_fin hx
  have va := val_abs hx
  have hF0 : 0 ≤ Real.artanh |val x| := Real.artanh_nonneg (abs_nonneg _)
  unfold a2AtanhFast
  simp only []
  rw [abs_word]
  rw [← va] at hA1 hA2
  obtain ⟨fu, hu1, hu2, harg⟩ := a2_atanh_arg fa hA1 hA2
  obtain ⟨fk, hk⟩ := a2_one_plus hI fu hu1 hu2
  rw [va] at harg
  have hF2 : 0 ≤ 2 * Real.artanh |val x| := by linarith only [hF0]
  have hc4 := a2_combine hF2 hk harg (by norm_num)
  set r := a2Ker P (a2Vh (a2AtU (ExecFloat.Binary.abs x))) (a2Vl (a2AtU (ExecFloat.Binary.abs x)))
    0#32
  -- `r ≥ log(1 + u)·(1 - 2^-23) ≥ 2^-100`
  have hL : 1 / 2 ^ 14 ≤ Real.log (1 + val (a2AtU (ExecFloat.Binary.abs x))) := by
    have h0 : (0 : ℝ) < 1 + val (a2AtU (ExecFloat.Binary.abs x)) := by linarith only [hu1]
    have := (Mathri.Real.log_bounds h0).1
    have e : 1 - 1 / (1 + val (a2AtU (ExecFloat.Binary.abs x))) =
        val (a2AtU (ExecFloat.Binary.abs x)) / (1 + val (a2AtU (ExecFloat.Binary.abs x))) := by
      field_simp; ring
    have h2 : 1 / 2 ^ 14 ≤ val (a2AtU (ExecFloat.Binary.abs x)) /
        (1 + val (a2AtU (ExecFloat.Binary.abs x))) := by
      rw [le_div_iff₀ h0]; linarith only [hu1]
    linarith only [this, e, h2]
  have hr : 1 / 2 ^ 100 ≤ val r := by
    have := (abs_le.1 hk).1
    have h2 : 2 * (1 / 2 ^ 24) * Real.log (1 + val (a2AtU (ExecFloat.Binary.abs x))) ≤
        1 / 2 * Real.log (1 + val (a2AtU (ExecFloat.Binary.abs x))) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hL])
    have h3 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 * (1 / 2 ^ 14) := by norm_num
    linarith only [this, h2, hL, h3]
  obtain ⟨fh, vh⟩ := half_exact fk hr
  refine a2_odd artanh_odd hx fh hF0 ?_
  rw [vh]
  have e : val r / 2 - Real.artanh |val x| = (val r - 2 * Real.artanh |val x|) / 2 := by ring
  rw [e, abs_div, abs_two]
  linarith only [hc4]

/-- **`atanhf_p2`**: within `2^2` ulp, from a fallback within `1` ulp that keeps the ends. -/
theorem a2AtanhF_spec {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {slow : Binary32 → Binary32}
    (hs : AtanhSpec32 slow 0) : AtanhSpec32 (a2AtanhF P slow) 2 := by
  obtain ⟨hs1, hp1, hm1, hdom, hnan, hz⟩ := hs
  have hslow : ∀ x : Binary32, ¬ (Fin32 x ∧ |val x| < 1 ∧ val x ≠ 0) →
      a2AtanhF P slow x = slow x := by
    intro x hx
    unfold a2AtanhF
    refine ite_eq_right_iff.2 (fun h => absurd ?_ hx)
    obtain ⟨f, h1, h2⟩ := atanh_val h
    refine ⟨f, by linarith only [h2], fun h0 => ?_⟩
    rw [h0, abs_zero] at h1; linarith only [h1]
  obtain ⟨fp, vp⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  obtain ⟨fn, vn⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · by_cases hc : a2AtanhCond x
    · have hq : a2AtanhF P slow x = a2AtanhFast P x := by unfold a2AtanhF; exact (ite_eq_left_iff.2 (fun h => absurd hc h))
      rw [hq]; exact atanh_fast hI hc
    · have hq : a2AtanhF P slow x = slow x := by unfold a2AtanhF; exact (ite_eq_right_iff.2 (fun h => absurd h hc))
      rw [hq]
      obtain ⟨hf, hb⟩ := hs1 x hx h1
      exact ⟨hf, slow_le hb⟩
  · rw [hslow _ (fun hc => by rw [vp] at hc; norm_num at hc)]; exact hp1
  · rw [hslow _ (fun hc => by rw [vn] at hc; norm_num at hc)]; exact hm1
  · rw [hslow x (fun hc => hx ⟨hc.1, hc.2.1.le⟩)]; exact hdom x hx
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow x (fun hc => hc.2.2 h)]
    exact hz x hx h

/-! ## The programs -/

theorem a2AsinhFn_spec {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {f0 : Mathri.IR.Fn1}
    (hs : AsinhSpec32 f0.run 0) (name : String) : AsinhSpec32 (a2AsinhFn P f0.body name).run 2 := by
  rw [show (a2AsinhFn P f0.body name).run = a2AsinhF P f0.run from
    funext (a2AsinhFn_run P (fun _ => rfl) name)]
  exact a2AsinhF_spec hI hs

theorem a2AcoshFn_spec {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {f0 : Mathri.IR.Fn1}
    (hs : AcoshSpec32 f0.run 0) (name : String) : AcoshSpec32 (a2AcoshFn P f0.body name).run 2 := by
  rw [show (a2AcoshFn P f0.body name).run = a2AcoshF P f0.run from
    funext (a2AcoshFn_run P (fun _ => rfl) name)]
  exact a2AcoshF_spec hI hs

theorem a2AtanhFn_spec {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {f0 : Mathri.IR.Fn1}
    (hs : AtanhSpec32 f0.run 0) (name : String) : AtanhSpec32 (a2AtanhFn P f0.body name).run 2 := by
  rw [show (a2AtanhFn P f0.body name).run = a2AtanhF P f0.run from
    funext (a2AtanhFn_run P (fun _ => rfl) name)]
  exact a2AtanhF_spec hI hs

end Mathri.Asinh
