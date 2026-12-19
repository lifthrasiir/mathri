/-
`mathri_tanh_p0` outside round-to-nearest (`Mathri.AltMode64`): in round-down, round-up and
round-toward-zero, on `|x|` below the word `0x40330fc1931f09ca` (`19.06…`, where `p0` returns
`±1`; the bound also excludes NaN and `±∞`), the program of every mode (`Mathri.Sinh.thaFn`,
printed as `mathri_tanh_p0_any`), faithful (`tha_spec`) and keeping `±0`; elsewhere `p0`'s program
in round-to-nearest, which keeps the ends of `TanhEnds64`. With FMA only: the program of every
mode needs it.
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhFn
public import Mathri.Sinh.F64.P0.GenTanh
public import Mathri.Sinh.Promise
public import Mathri.Promise.Alt64
public import Mathri.Sinh.F64.P2.Inst
import Mathri.Sinh.F64.AnyMode.TanhPath
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.TanhInst

open Mathri.Sinh Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1D)

/-- The promise of `mathri_tanh_<acc>`, of the function a program computes. -/
def tanhOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => TanhSpec64CR g
  | .p n => TanhSpec64 g n

theorem tha_cond {x : Binary64} (h : alt64Cond wTanhAny x) :
    Fin64 x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wTanhAny.toNat = 0x40330fc1931f09ca from rfl] at h
  have hw := toNatBits_lt64 x
  exact ⟨(fin_iff_word64 x).2 (by omega), h⟩

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes below `wTanhAny`, and keeps `±0`. -/
theorem tanh_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : TanhSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : TanhSpec64 (f.runAlt64 g wTanhAny m) p := by
  obtain ⟨hp0, hinf, hninf, hnan, hzero⟩ := hf
  have hslow : ∀ x : Binary64, ¬ Fin64 x → f.runAlt64 g wTanhAny m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (tha_cond h.2).1 hx)]
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wTanhAny x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wTanhAny m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wTanhAny x) → f.runAlt64 g wTanhAny m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wTanhAny x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx (tha_cond hc'.2).2
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.tanh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      nlinarith only [h1, h0]
    · rw [hrn x hc']; exact hp0 x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc))]
    exact hnan x hx
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wTanhAny x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- The program of every mode, printed as `name`. -/
def anyTanh (name : String) : Fn1D := thaFn Mathri.Exp.F64.Inst.E name

theorem anyTanh_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x)
    (hxa : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x40330fc1931f09ca) :
    Fin64 ((anyTanh name).runM m x) ∧
      |val ((anyTanh name).runM m x) - Real.tanh (val x)| ≤ ulp (Real.tanh (val x)) := by
  unfold anyTanh; rw [thaFn_runM]; exact tha_spec Mathri.Exp.F64.Inst.inst hm hx hxa

theorem anyTanh_zero (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h0 : val x = 0) : (anyTanh name).runM m x = x := by
  unfold anyTanh; rw [thaFn_runM]
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    by_contra h; exact (val_word_sign x hx).2.2.1 h h0
  unfold thaF
  dsimp only
  rw [ite_eq_left (by simp only [wAbsMask]; rw [word64_abs_toNat, hw]; decide)]

/-- `mathri_tanh_p0`, `anyTanh` (as `mathri_tanh_p0_any`) outside round-to-nearest. -/
def tanh_p0 : AltMode64 :=
  ⟨tanh, tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh Sinh.F64.P0.GenTanh.tanh_p0,
    anyTanh "mathri_tanh_p0_any", wTanhAny,
    fun m hm => tanh_alt64_spec le_rfl Sinh.F64.P0.GenTanh.tanh_p0.sound (anyTanh_spec _)
      (anyTanh_zero _) m hm,
    "Mathri.Sinh.F64.AnyMode.TanhInst.tanh_p0"⟩

/-- `mathri_tanh_p2`, `anyTanh` (as `mathri_tanh_p2_any`) outside round-to-nearest. -/
def tanh_p2 : AltMode64 :=
  ⟨tanh, tanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofTanh Sinh.F64.P2.Inst.tanh_p2,
    anyTanh "mathri_tanh_p2_any", wTanhAny,
    fun m hm => tanh_alt64_spec (by decide) Sinh.F64.P2.Inst.tanh_p2.sound (anyTanh_spec _)
      (anyTanh_zero _) m hm,
    "Mathri.Sinh.F64.AnyMode.TanhInst.tanh_p2"⟩

end Mathri.Sinh.F64.AnyMode.TanhInst
