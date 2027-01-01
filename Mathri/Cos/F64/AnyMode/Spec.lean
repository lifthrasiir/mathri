/-
What the programs of `cos` in every rounding mode share: `|cos x|` from below, the row `k + 64`, the tiny
inputs, and the promise of a `_pN` that runs another program outside round-to-nearest (`cos_alt64_le`).
-/
module

public import Mathri.Sin.F64.AnyMode.Spec
public import Mathri.Cos.Promise
import Mathri.Cos.F64.Lower
import Mathri.Sin.F64.RelLower
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Cos

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `|cos x|` from below, beside `|x|`, for `|x| < 2^29`. -/
theorem cos_low_rel {x : ℝ} (hg : OnGrid x) (hhi : |x| < 2 ^ 29) :
    1 / 2 ^ 70 ≤ |Real.cos x| ∧ |x| ≤ 2 ^ 84 * |Real.cos x| := by
  rcases lt_or_ge |x| 1 with h | h
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    have h2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) h.le
    have h3 := le_abs_self (Real.cos x)
    constructor <;> linarith only [h1, h2, h3, h]
  · have h1 := sc_lower_rel hg h (hhi.trans (by norm_num))
    have h2 := mul_le_of_le_one_left (abs_nonneg (Real.cos x)) (Real.abs_sin_le_one x)
    refine ⟨(by norm_num : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 61).trans (d1_cos_lower hg (hhi.trans ?_)),
      by linarith only [h1, h2, abs_nonneg x]⟩
    rw [show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) by norm_cast]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

/-- The row `k + 64` is that of `cos`. -/
theorem sin_row (x : ℝ) : Real.sin (x + (64#32).toNat * Real.pi / 128) = Real.cos x := by
  rw [show x + (64#32).toNat * Real.pi / 128 = x + Real.pi / 2 by
    rw [show (64#32).toNat = 64 from rfl]; push_cast; ring, Real.sin_add_pi_div_two]

/-- Below `2^-27`, `1` is within an ulp of `cos x`. -/
theorem cos_tiny_ulp {x : Binary64} (hb : |val x| < 1 / 2 ^ 27) :
    Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - Real.cos (val x)| ≤
        ulp (Real.cos (val x)) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  refine ⟨f1, ?_⟩
  rw [v1]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := val x)
  have h2 := Real.cos_le_one (val x)
  have h3 : val x ^ 2 ≤ 1 / 2 ^ 54 := by
    rw [← sq_abs]
    calc |val x| ^ 2 ≤ (1 / 2 ^ 27) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb.le 2
      _ = _ := by norm_num
  refine le_trans ?_ (ulp_ge _)
  push_cast
  rw [abs_of_nonneg (by linarith only [h2]), abs_of_nonneg (by linarith only [h1, h3]),
    show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  linarith only [h1, h3]

/-- A program of `cos` within `2^p` ulp, run outside round-to-nearest as `g` where `|x|`'s word is
below `b`, `g` within `2^q` ulp there, `q ≤ p` (`Mathri.AltMode64`). -/
theorem cos_alt64_le {f g : Fn1D} {p q : ℤ} (hp : q ≤ p) (hf : CosSpec64 f.run p) {b : BitVec 64} {m : Mode}
    (hm : m.InC) (hg : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, alt64Cond b x →
      Fin64 x ∧ Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.cos (val x)| ≤ 2 ^ q * ulp (Real.cos (val x))) :
    CosSpec64 (f.runAlt64 g b m) p := by
  obtain ⟨h1, h2⟩ := hf
  have key : ∀ x, f.runAlt64 g b m x = f.run x ∨
      (alt64Cond b x ∧ (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g b m x = g.runM m x) := by
    intro x
    unfold Fn1D.runAlt64
    split_ifs with h
    · exact .inr ⟨h.2, hm.resolve_left h.1, rfl⟩
    · exact .inl rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨hc, hd, h⟩ <;> rw [h]
    · exact h1 x hx
    · obtain ⟨-, g1, g2⟩ := hg hd hc
      refine ⟨g1, g2.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp) ?_)⟩
      exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)
  · rcases key x with h | ⟨hc, hd, -⟩
    · rw [h]; exact h2 x hx
    · exact absurd (hg hd hc).1 hx

/-- A program of `cos` within `2^p` ulp, `p ≥ 0`, run outside round-to-nearest as `g` where `|x|`'s word is
below `b`, `g` faithful there (`Mathri.AltMode64`). -/
theorem cos_alt64_of {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : CosSpec64 f.run p) {b : BitVec 64} {m : Mode}
    (hm : m.InC) (hg : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, alt64Cond b x →
      Fin64 x ∧ Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.cos (val x)| ≤ ulp (Real.cos (val x))) :
    CosSpec64 (f.runAlt64 g b m) p :=
  cos_alt64_le hp hf hm fun hd x hc => by
    rw [zpow_zero, one_mul]; exact hg hd hc

end Mathri.Cos
