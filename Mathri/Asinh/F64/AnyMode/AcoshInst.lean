/-
The promise of `acosh` of binary64 for a program that runs another one, right in round-down, round-up and
round-toward-zero, below a bound on `|x|` (`acosh_alt64_spec`).
-/
module

public import Mathri.Asinh.F64.P0.Gen
public import Mathri.Asinh.F64.P3.Gen
public import Mathri.Asinh.Promise
public import Mathri.Promise.Alt64
public import Mathri.Asinh.F64.P1.Inst
public import Mathri.Asinh.F64.P26.Inst
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.AcoshInst

open Mathri.Asinh Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1D)

/-- The promise of `mathri_acosh_<acc>`, of the function a program computes. -/
def acoshOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => AcoshSpec64CR g
  | .p n => AcoshSpec64 g n

theorem acm_cond {b : BitVec 64} (hb : b.toNat ≤ 0x7ff0000000000000) {x : Binary64} (h : alt64Cond b x) :
    Fin64 x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < b.toNat := by
  unfold alt64Cond at h
  rw [word64_abs_toNat] at h
  have hw := toNatBits_lt64 x
  exact ⟨(fin_iff_word64 x).2 (by omega), h⟩

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest, and
in the directed modes below `b` `g` is faithful from `1` up and a NaN below. -/
theorem acosh_alt64_spec {f g : Fn1D} {b : BitVec 64} (hb : b.toNat ≤ 0x7ff0000000000000)
    {p : ℤ} (hp : 0 ≤ p) (hf : AcoshSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      1 ≤ val x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < b.toNat →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.arcosh (val x)| ≤ ulp (Real.arcosh (val x)))
    (hn : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x < 1 → ExecFloat.Binary.toNatBits x % 2 ^ 63 < b.toNat →
      ExecFloat.Binary.isNaN (g.runM m x) = true)
    (m : Mode) (hm : m.InC) : AcoshSpec64 (f.runAlt64 g b m) p := by
  obtain ⟨hp0, hinf, hnan⟩ := hf
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g b m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (acm_cond hb h.2).1 hx)]
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond b x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g b m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond b x) →
      f.runAlt64 g b m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond b x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx h1 (acm_cond hb hc'.2).2
      refine ⟨f1, e1.trans ?_⟩
      have k1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have k0 : 0 ≤ ulp (Real.arcosh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      nlinarith only [k1, k0]
    · rw [hrn x hc']; exact hp0 x hx h1
  · rw [hslow inf64 (by decide)]; exact hinf
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond b x
    · obtain ⟨hd, he⟩ := hdir x hc'
      obtain ⟨fx, hw⟩ := acm_cond hb hc'.2
      rw [he]
      exact hn m hd x fx (not_le.1 (fun h => hx ⟨fx, h⟩)) hw
    · rw [hrn x hc']; exact hnan x hx hi

end Mathri.Asinh.F64.AnyMode.AcoshInst
