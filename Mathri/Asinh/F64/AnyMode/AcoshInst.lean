/-
`mathri_acosh_p0` outside round-to-nearest (`Mathri.AltMode64`): in round-down, round-up and
round-toward-zero, on `|x| < 2^25` (read off the word, which also excludes NaN and `±∞`), the
program of every mode (`Mathri.Asinh.acmFn`, printed as `mathri_acosh_p0_any`): faithful on
`x ≥ 1` (`acm_spec`), a NaN below `1` (`acm_nan`); elsewhere `p0`'s program in round-to-nearest,
whose `log(2x)` branch is not faithful in the directed modes. With FMA only: the program of every
mode needs it.
-/
module

public import Mathri.Asinh.F64.AnyMode.AcoshFn
public import Mathri.Asinh.F64.P0.Gen
public import Mathri.Asinh.F64.P3.Gen
public import Mathri.Asinh.Promise
public import Mathri.Promise.Alt64
public import Mathri.Asinh.F64.P1.Inst
public import Mathri.Asinh.F64.P26.Inst
public import Mathri.Log2.F64.AnyMode.Inst
import Mathri.Asinh.F64.AnyMode.AcoshPath
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.AcoshInst

open Mathri.Asinh Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1D)

/-- The word of `2^25`: the C entry runs the program of every mode on `|x|` below it. -/
def wAcoshAny : BitVec 64 := 0x4180000000000000#64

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

/-- The program of every mode, printed as `name`. -/
def anyAcosh (name : String) : Fn1D := acmFn Log2.F64.Data.W name

theorem anyAcosh_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h1 : 1 ≤ val x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4180000000000000) :
    Fin64 ((anyAcosh name).runM m x) ∧
      |val ((anyAcosh name).runM m x) - Real.arcosh (val x)| ≤ ulp (Real.arcosh (val x)) := by
  unfold anyAcosh; rw [acmFn_runM]
  exact acm_spec Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK hm hx h1 hw

theorem anyAcosh_nan (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h1 : val x < 1)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4180000000000000) :
    ExecFloat.Binary.isNaN ((anyAcosh name).runM m x) = true := by
  unfold anyAcosh; rw [acmFn_runM]; exact acm_nan m _ hx h1 hw

/-- `mathri_acosh_p0`, `anyAcosh` (as `mathri_acosh_p0_any`) outside round-to-nearest. -/
def acosh_p0 : AltMode64 :=
  ⟨acosh, acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P0.Gen.acosh_p0,
    anyAcosh "mathri_acosh_p0_any", wAcoshAny,
    fun m hm => acosh_alt64_spec (b := wAcoshAny) (by decide) le_rfl Asinh.F64.P0.Gen.acosh_p0.sound (anyAcosh_spec _)
      (anyAcosh_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.AcoshInst.acosh_p0"⟩

/-- `mathri_acosh_p1`, `anyAcosh` (as `mathri_acosh_p1_any`) outside round-to-nearest. -/
def acosh_p1 : AltMode64 :=
  ⟨acosh, acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P1.Inst.acosh_p1,
    anyAcosh "mathri_acosh_p1_any", wAcoshAny,
    fun m hm => acosh_alt64_spec (b := wAcoshAny) (by decide) (by decide) Asinh.F64.P1.Inst.acosh_p1.sound (anyAcosh_spec _)
      (anyAcosh_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.AcoshInst.acosh_p1"⟩

/-- `mathri_acosh_p3`, `anyAcosh` (as `mathri_acosh_p3_any`) outside round-to-nearest. -/
def acosh_p3 : AltMode64 :=
  ⟨acosh, acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P3.Gen.acosh_p3,
    anyAcosh "mathri_acosh_p3_any", wAcoshAny,
    fun m hm => acosh_alt64_spec (b := wAcoshAny) (by decide) (by decide) Asinh.F64.P3.Gen.acosh_p3.sound (anyAcosh_spec _)
      (anyAcosh_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.AcoshInst.acosh_p3"⟩

/-- `mathri_acosh_p26`, `anyAcosh` (as `mathri_acosh_p26_any`) outside round-to-nearest. -/
def acosh_p26 : AltMode64 :=
  ⟨acosh, acoshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAcosh Asinh.F64.P26.Inst.acosh_p26,
    anyAcosh "mathri_acosh_p26_any", wAcoshAny,
    fun m hm => acosh_alt64_spec (b := wAcoshAny) (by decide) (by decide) Asinh.F64.P26.Inst.acosh_p26.sound (anyAcosh_spec _)
      (anyAcosh_nan _) m hm,
    "Mathri.Asinh.F64.AnyMode.AcoshInst.acosh_p26"⟩

end Mathri.Asinh.F64.AnyMode.AcoshInst
