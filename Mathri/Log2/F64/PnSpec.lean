/-
The binary64 `log2_pN` and `log_pN` (`Mathri.Log2.lr64F`) against their promises: within `2^N` ulp.

On a positive normal `x` (read off the word, which also excludes NaN, ±∞, zeros and negatives) the
fast path is within `2^N` ulp (`lr64Fast_spec`). Elsewhere the result is the fallback's, `p0`, which
keeps the ends of `Log2SpecEnds64` and is within 1 ulp (`lr64G_spec`).
-/
module

public import Mathri.Log2.F64.PnCore
import Mathri.F64.Bits
import Mathri.F64.Special
public import Mathri.Log2.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The test of the fast path holds only on positive normal numbers. -/
private theorem lr64_cond {x : Binary64}
    (h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat) :
    Fin64 x ∧ 2 ^ (-1022 : ℤ) ≤ val x := by
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show wMinN.toNat = 2 ^ 52 from rfl, show wNormW.toNat = 0x7fe0000000000000 from rfl] at h
  have h1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have h63 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hpos := (sign_word hf (by omega)).1 (by omega)
  have hc := word_cmp hf (c := 2 ^ 52) le_rfl
  have hw' : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
  rw [hw', abs_of_pos hpos, h63] at hc
  rcases lt_or_eq_of_le h1.1 with h2 | h2
  · exact (hc.2.2 h2).le
  · exact (hc.2.1 h2.symm).ge

set_option maxRecDepth 8000 in
/-- **Within `2^p` ulp** of `log_b x`, from a fast path within `2^p` ulp on positive normal `x`
(`p ≥ 0`) and a fallback within 1 ulp that keeps the ends. -/
theorem lr64G_spec {b2 : Bool} {p : ℕ} {fast slow : Binary64 → Binary64}
    (hf : ∀ x : Binary64, Fin64 x → 2 ^ (-1022 : ℤ) ≤ val x → Fin64 (fast x) ∧
      |val (fast x) - Real.log (val x) / baseL b2| ≤ 2 ^ (p : ℤ) * ulp (Real.log (val x) / baseL b2))
    (hs : ∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (slow x) ∧
      |val (slow x) - Real.log (val x) / baseL b2| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / baseL b2))
    (he : Log2SpecEnds64 slow) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (lq64G fast slow x) ∧
      |val (lq64G fast slow x) - Real.log (val x) / baseL b2| ≤
        2 ^ (p : ℤ) * ulp (Real.log (val x) / baseL b2)) ∧ Log2SpecEnds64 (lq64G fast slow) := by
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ 2 ^ (-1022 : ℤ) ≤ val x) → lq64G fast slow x = slow x := by
    intro x hx
    unfold lq64G
    rw [ite_eq_right_iff.2 (fun h => absurd (lr64_cond h) hx)]
  obtain ⟨hz, hneg, hnan, hinf, hninf⟩ := he
  refine ⟨fun x hx hpos => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat
    · have hq : lq64G fast slow x = fast x := by unfold lq64G; rw [ite_eq_left hc]
      rw [hq]
      exact hf x hx (lr64_cond hc).2
    · have hq : lq64G fast slow x = slow x := by unfold lq64G; rw [ite_eq_right hc]
      rw [hq]
      obtain ⟨hf, hb⟩ := hs x hx hpos
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans
        (ulp_ge (Real.log (val x) / baseL b2))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (p : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslow x (fun hc => by
      have : (0 : ℝ) < 2 ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
      linarith only [hc.2, h, this])]
    exact hz x hx h
  · rw [hslow x (fun hc => by
      have : (0 : ℝ) < 2 ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
      linarith only [hc.2, h, this])]
    exact hneg x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **`log2_pN`** as a program, around a fallback `f0` (`p0`): within `2^p` ulp, with no axiom. -/
theorem lr64Fn_log2 {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst true P Q c c0 φ p) {f0 : Mathri.IR.Fn1D}
    (hs : Log2Spec64 f0.run 0) (name : String) : Log2Spec64 (lr64Fn P Q f0.body name).run p := by
  rw [show (lr64Fn P Q f0.body name).run = lr64F P Q f0.run from
    funext (lr64Fn_run P Q (fun _ => rfl) name)]
  have e : ∀ v : ℝ, Real.log v / baseL true = Real.logb 2 v := fun v => by
    rw [baseL_true]; rfl
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lr64G_spec (b2 := true) (p := p) (fast := lr64Fast P Q) (slow := f0.run)
    (fun _ hx hn => lr64Fast_spec hI hx hn) (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

end Mathri.Log2
