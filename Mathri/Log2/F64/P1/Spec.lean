/-
The binary64 `log2_p1` and `log_p1` (`Mathri.Log2.lq64F`) against their promises: within 2 ulp.

On a positive normal `x` (read off the word, which also excludes NaN, ±∞, zeros and negatives) the
fast path is within 2 ulp (`lq64Fast_spec`). Elsewhere the result is the fallback's, `p0`, which
keeps the ends of `Log2SpecEnds64` and is within 1 ulp (`lq64F_spec`).
-/
module

public import Mathri.Log2.F64.P1.Core
import Mathri.F64.Bits
import Mathri.F64.Special
public import Mathri.Log2.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The test of the fast path holds only on positive normal numbers. -/
theorem lq64_cond {x : Binary64}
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

/-- What a fast path promises on positive normal `x`: within 2 ulp of `log_b x`. -/
def LQ64FastOK (b2 : Bool) (fast : Binary64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 2 ^ (-1022 : ℤ) ≤ val x → Fin64 (fast x) ∧
    |val (fast x) - Real.log (val x) / baseL b2| ≤ 2 * ulp (Real.log (val x) / baseL b2)

/-- Off the positive normal numbers the function is the fallback. -/
private theorem lq64G_slow (fast slow : Binary64 → Binary64) {x : Binary64}
    (hx : ¬ (Fin64 x ∧ 2 ^ (-1022 : ℤ) ≤ val x)) : lq64G fast slow x = slow x := by
  unfold lq64G
  rw [ite_eq_right_iff.2 (fun h => absurd (lq64_cond h) hx)]

set_option maxRecDepth 8000 in
/-- The function keeps the ends that the fallback keeps. -/
theorem lq64G_ends (fast : Binary64 → Binary64) {slow : Binary64 → Binary64}
    (he : Log2SpecEnds64 slow) : Log2SpecEnds64 (lq64G fast slow) := by
  obtain ⟨hz, hneg, hnan, hinf, hninf⟩ := he
  have h0 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [lq64G_slow fast slow (fun hc => by linarith only [hc.2, h, h0])]
    exact hz x hx h
  · rw [lq64G_slow fast slow (fun hc => by linarith only [hc.2, h, h0])]
    exact hneg x hx h
  · rw [lq64G_slow fast slow (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [lq64G_slow fast slow (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [lq64G_slow fast slow (fun hc => absurd hc.1 (by decide))]; exact hninf

set_option maxRecDepth 8000 in
/-- **Within 2 ulp** of `log_b x`, from a fast path within 2 ulp on positive normal `x` and a
fallback within 1 ulp that keeps the ends. -/
theorem lq64G_spec {b2 : Bool} {fast slow : Binary64 → Binary64} (hf : LQ64FastOK b2 fast)
    (hs : ∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (slow x) ∧
      |val (slow x) - Real.log (val x) / baseL b2| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / baseL b2))
    (he : Log2SpecEnds64 slow) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (lq64G fast slow x) ∧
      |val (lq64G fast slow x) - Real.log (val x) / baseL b2| ≤
        2 ^ (1 : ℤ) * ulp (Real.log (val x) / baseL b2)) ∧ Log2SpecEnds64 (lq64G fast slow) := by
  refine ⟨fun x hx hpos => ?_, lq64G_ends fast he⟩
  · by_cases hc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - wMinN).toNat < wNormW.toNat
    · have hq : lq64G fast slow x = fast x := by unfold lq64G; rw [ite_eq_left hc]
      rw [hq, zpow_one]
      exact hf x hx (lq64_cond hc).2
    · have hq : lq64G fast slow x = slow x := by unfold lq64G; rw [ite_eq_right hc]
      rw [hq]
      obtain ⟨hf, hb⟩ := hs x hx hpos
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans
        (ulp_ge (Real.log (val x) / baseL b2))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1 : ℤ) := by norm_num
      exact mul_le_mul_of_nonneg_right this hu

/-- **Within 2 ulp** of `log_b x`, from a fallback within 1 ulp that keeps the ends. -/
theorem lq64F_spec {b2 : Bool} {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst b2 P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {slow : Binary64 → Binary64}
    (hs : ∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (slow x) ∧
      |val (slow x) - Real.log (val x) / baseL b2| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / baseL b2))
    (he : Log2SpecEnds64 slow) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (lq64F P slow x) ∧
      |val (lq64F P slow x) - Real.log (val x) / baseL b2| ≤
        2 ^ (1 : ℤ) * ulp (Real.log (val x) / baseL b2)) ∧ Log2SpecEnds64 (lq64F P slow) :=
  lq64G_spec (fun _ hx hn => lq64Fast_spec hI hx hn) hs he

/-- **`log2_p1`** around any fast path: within 2 ulp, with no axiom. -/
private theorem lq64G_log2 {fast slow : Binary64 → Binary64} (hf : LQ64FastOK true fast)
    (hs : Log2Spec64 slow 0) : Log2Spec64 (lq64G fast slow) 1 := by
  have e : ∀ v : ℝ, Real.log v / baseL true = Real.logb 2 v := fun v => by
    rw [baseL_true]; rfl
  obtain ⟨hs1, he⟩ := hs
  obtain ⟨h1, h2⟩ := lq64G_spec hf (slow := slow) (fun x hx hp => by rw [e]; exact hs1 x hx hp) he
  exact ⟨fun x hx hp => by have := h1 x hx hp; rwa [e] at this, h2⟩

/-- **`log2_p1`**: within 2 ulp, with no axiom. -/
private theorem lq64F_log2 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {slow : Binary64 → Binary64}
    (hs : Log2Spec64 slow 0) : Log2Spec64 (lq64F P slow) 1 :=
  lq64G_log2 (fun _ hx hn => lq64Fast_spec hI hx hn) hs

/-- **`log2_p1`** as a program, around a fallback `f0` (`p0`). -/
theorem lq64Fn_log2 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {f0 : Mathri.IR.Fn1D}
    (hs : Log2Spec64 f0.run 0) (name : String) : Log2Spec64 (lq64Fn P f0.body name).run 1 := by
  rw [show (lq64Fn P f0.body name).run = lq64F P f0.run from
    funext (lq64Fn_run P (fun _ => rfl) name)]
  exact lq64F_log2 hI hs

end Mathri.Log2
