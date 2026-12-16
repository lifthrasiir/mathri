/-
The binary64 `sinh_p2` (`Mathri.Sinh.h2SinhFn`) is within 4 ulp (`h2SinhFn_spec`): on
`[2^-27, 1/2)` in magnitude the polynomial (`h2ShPoly_spec`, 2 ulp), on `[1/2, 26)` the kernel's
difference (`h2Sh_spec`, 4 ulp), each with the sign of `x` put back (`h2Sgn_spec`); elsewhere `f0`,
`p0` in practice, faithful.
-/
module

public import Mathri.Sinh.F64.P2.Odd
public import Mathri.Sinh.F64.P2.SinhExp
public import Mathri.Sinh.F64.P2.SinhPoly
public import Mathri.Sinh.Spec
import Mathri.F64.Abs
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem h2_ulp_nonneg (v : ℝ) : 0 ≤ ulp v := le_trans (by positivity) (ulp_ge v)

/-- A faithful bound is within `2^p` ulp for `0 ≤ p`. -/
theorem h2_weaken {y v : ℝ} {p : ℤ} (hp : 0 ≤ p) (h : |y - v| ≤ 2 ^ (0 : ℤ) * ulp v) :
    |y - v| ≤ 2 ^ p * ulp v :=
  h.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp) (h2_ulp_nonneg v))

theorem h2_half : wHalfB.toNat = 0x3fe0000000000000 := rfl
theorem h2_wordAbsHalf : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
theorem h2_w26' : wordAbs 0x403a000000000000 = 26 := by unfold wordAbs; norm_num

/-- `sinh` below `26` stays below `2^1024`. -/
theorem h2_sinh_lt {v : ℝ} (h : |v| < 26) : |Real.sinh v| < 2 ^ 1024 := by
  rw [Real.abs_sinh]
  have e1 : Real.exp |v| < 2 ^ 1024 := by
    have := Real.exp_one_lt_d9
    calc Real.exp |v| ≤ Real.exp 26 := Real.exp_le_exp.2 h.le
      _ = Real.exp 1 ^ 26 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 26 := pow_lt_pow_left₀ (by linarith only [this]) (Real.exp_pos 1).le (by norm_num)
      _ < 2 ^ 1024 := by norm_num
  rw [Real.sinh_eq]
  have := Real.exp_pos (-|v|)
  linarith only [e1, this]

set_option maxRecDepth 100000 in
/-- **The shell** of `sinh`. -/
theorem h2SinhG_spec {lo hi f0 : Binary64 → Binary64}
    (hlo : ∀ a : Binary64, Fin64 a → 1 / 2 ^ 27 ≤ val a → val a < 1 / 2 →
      Fin64 (lo a) ∧ |val (lo a) - Real.sinh (val a)| ≤ 4 * ulp (Real.sinh (val a)))
    (hhi : ∀ a : Binary64, Fin64 a → 1 / 2 ≤ val a → val a < 26 →
      Fin64 (hi a) ∧ |val (hi a) - Real.sinh (val a)| ≤ 4 * ulp (Real.sinh (val a)))
    (h0 : SinhSpec64 f0 0) : SinhSpec64 (h2OddG wHalfB w26B lo hi f0) 2 := by
  obtain ⟨h0f, h0o, h0u, h0i, h0ni, h0n, h0z⟩ := h0
  have hoff : ∀ x : Binary64, ¬ (0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000) →
      h2OddG wHalfB w26B lo hi f0 x = f0 x := fun x h =>
    h2OddG_off _ _ _ _ _ _ (by rw [show w26B.toNat = 0x403a000000000000 from rfl]; exact h)
  have hnf : ∀ x : Binary64, ¬ Fin64 x → h2OddG wHalfB w26B lo hi f0 x = f0 x := fun x hx =>
    hoff x (by have := h2_nonfin_word hx; omega)
  -- on the range, `|x| < 26`
  have hin : ∀ x : Binary64, Fin64 x →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000 → |val x| < 26 := by
    intro x hx h
    have := (word_cmp hx (c := 0x403a000000000000) (by norm_num)).1 h
    rwa [h2_w26'] at this
  refine ⟨fun x hx hc => ?_, fun x hx hc => ?_, fun x hx hc => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx hz => ?_⟩
  · by_cases h : 0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403a000000000000
    · obtain ⟨h1, h2⟩ := h
      rw [h2OddG_on wHalfB w26B lo hi f0 x h1 (by rw [show w26B.toNat = 0x403a000000000000 from rfl]; exact h2)]
      have fa := abs_fin hx
      have va := val_abs hx
      have hlo27 := word_ge hx (c := 0x3e40000000000000) (by norm_num) (by omega)
      rw [h2_wordAbsLo27] at hlo27
      have hr : Fin64 (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < wHalfB.toNat
          then lo (ExecFloat.Binary.abs x) else hi (ExecFloat.Binary.abs x)) ∧
          |val (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < wHalfB.toNat
            then lo (ExecFloat.Binary.abs x) else hi (ExecFloat.Binary.abs x)) -
            Real.sinh (|val x|)| ≤ 4 * ulp (Real.sinh (|val x|)) := by
        rw [h2_half]
        split_ifs with hh
        · have := (word_cmp hx (c := 0x3fe0000000000000) (by norm_num)).1 hh
          rw [h2_wordAbsHalf] at this
          rw [← va]; exact hlo _ fa (by rw [va]; exact hlo27) (by rw [va]; exact this)
        · have := word_ge hx (c := 0x3fe0000000000000) (by norm_num) hh
          rw [h2_wordAbsHalf] at this
          rw [← va]; exact hhi _ fa (by rw [va]; exact this) (by rw [va]; exact hin x hx h2)
      obtain ⟨fr, hr⟩ := hr
      have := h2Sgn_spec (F := Real.sinh) Real.sinh_neg hx fr hr
      exact ⟨this.1, by norm_num; exact this.2⟩
    · rw [hoff x h]
      obtain ⟨f1, h1⟩ := h0f x hx hc
      exact ⟨f1, h2_weaken (by norm_num) h1⟩
  · rw [hoff x (fun h => by
      have := h2_sinh_lt (hin x hx h.2)
      rw [abs_lt] at this; linarith only [this.2, hc])]
    exact h0o x hx hc
  · rw [hoff x (fun h => by
      have := h2_sinh_lt (hin x hx h.2)
      rw [abs_lt] at this; linarith only [this.1, hc])]
    exact h0u x hx hc
  · rw [hnf _ (by decide)]; exact h0i
  · rw [hnf _ (by decide)]; exact h0ni
  · rw [hnf x (fun hf => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf))]
    exact h0n x hx
  · have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra hne
      exact (val_word_sign x hx).2.2.1 hne hz
    rw [hoff x (by omega)]; exact h0z x hx hz

/-- **`sinh_p2`** is within 4 ulp, with `f0` faithful. -/
theorem h2SinhFn_spec {W : H2Words} {inv : ℚ} {M : ℕ} {l2l c3 c4 c5 : ℚ}
    {s3 s5 s7 s9 s11 s13 : ℚ} (hI : H2KerInst W inv M l2l c3 c4 c5)
    (hS : H2ShInst W s3 s5 s7 s9 s11 s13) {f0 : Mathri.IR.Fn1D} (h0 : SinhSpec64 f0.run 0)
    (name : String) : SinhSpec64 (h2SinhFn W f0 name).run 2 := by
  have e : (h2SinhFn W f0 name).run = h2OddG wHalfB w26B (h2ShPolyF W) (h2ShF W) f0.run :=
    funext (h2SinhFn_run W f0 name)
  rw [e]
  refine h2SinhG_spec (fun a fa a0 a1 => ?_) (fun a fa a0 a1 => ?_) h0
  · obtain ⟨f1, h1⟩ := h2ShPoly_spec hS fa a0 a1
    exact ⟨f1, h1.trans (by have := h2_ulp_nonneg (Real.sinh (val a)); linarith only [this])⟩
  · exact h2Sh_spec hI fa a0 a1

end Mathri.Sinh
