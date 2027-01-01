/-
The promise of `asinh` of binary64 for a program that runs another one, right in round-down, round-up and
round-toward-zero, below a bound on `|x|` (`asinh_alt64_spec`).
-/
module

public import Mathri.Asinh.F64.P0.Gen
public import Mathri.Asinh.F64.P3.Gen
public import Mathri.Asinh.Promise
public import Mathri.Promise.Alt64
public import Mathri.Asinh.F64.P26.Inst
public import Mathri.Asinh.F64.P1.Inst
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.AsinhInst

open Mathri.Asinh Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1D)

/-- The promise of `mathri_asinh_<acc>`, of the function a program computes. -/
def asinhOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => AsinhSpec64CR g
  | .p n => AsinhSpec64 g n

theorem asm_cond {b : BitVec 64} (hb : b.toNat ≤ 0x7ff0000000000000) {x : Binary64} (h : alt64Cond b x) :
    Fin64 x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < b.toNat := by
  unfold alt64Cond at h
  rw [word64_abs_toNat] at h
  have hw := toNatBits_lt64 x
  exact ⟨(fin_iff_word64 x).2 (by omega), h⟩

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ q`: `f` keeps it in round-to-nearest and `g`
has error at most `2^q` ulp in the directed modes below `b`, and keeps `±0`. -/
theorem asinh_alt64_grade {q : ℤ} {f g : Fn1D} {b : BitVec 64} (hb : b.toNat ≤ 0x7ff0000000000000)
    {p : ℤ} (hp : q ≤ p) (hf : AsinhSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < b.toNat →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.arsinh (val x)| ≤ 2 ^ q * ulp (Real.arsinh (val x)))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : AsinhSpec64 (f.runAlt64 g b m) p := by
  obtain ⟨hp0, hinf, hninf, hnan, hzero⟩ := hf
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g b m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (asm_cond hb h.2).1 hx)]
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond b x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g b m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond b x) → f.runAlt64 g b m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond b x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx (asm_cond hb hc'.2).2
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (2 : ℝ) ^ q ≤ 2 ^ p := zpow_le_zpow_right₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.arsinh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      exact mul_le_mul_of_nonneg_right h1 h0
    · rw [hrn x hc']; exact hp0 x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc))]
    exact hnan x hx
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond b x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

theorem asinh_alt64_spec {f g : Fn1D} {b : BitVec 64} (hb : b.toNat ≤ 0x7ff0000000000000)
    {p : ℤ} (hp : 0 ≤ p) (hf : AsinhSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < b.toNat →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.arsinh (val x)| ≤ ulp (Real.arsinh (val x)))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : AsinhSpec64 (f.runAlt64 g b m) p := by
  refine asinh_alt64_grade hb hp hf ?_ hz m hm
  simpa only [zpow_zero, one_mul] using hg

end Mathri.Asinh.F64.AnyMode.AsinhInst
