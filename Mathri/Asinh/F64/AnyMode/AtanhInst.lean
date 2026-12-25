/-
`mathri_atanh_p0` outside round-to-nearest (`Mathri.AltMode64`): in round-down, round-up and
round-toward-zero, on `|x| < 1` (read off the word, which also excludes NaN and `±∞`), the program
of every mode (`Mathri.Asinh.atmFn`, printed as `mathri_atanh_p0_any`), faithful (`atm_spec`) and
keeping `±0`; elsewhere `p0`'s program in round-to-nearest, which keeps the ends of
`AtanhEnds64` (`±1`, `|x| > 1`, NaN). With FMA only: the program of every mode needs it.
-/
module

public import Mathri.Asinh.F64.AnyMode.AtanhFn
public import Mathri.Asinh.F64.P0.Gen
public import Mathri.Asinh.F64.P2.Gen
public import Mathri.Asinh.Promise
public import Mathri.Promise.Alt64
public import Mathri.Asinh.F64.P26.Gen
public import Mathri.Asinh.F64.P1.Inst
public import Mathri.Log2.F64.AnyMode.Inst
import Mathri.Asinh.F64.AnyMode.AtanhPath
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.AtanhInst

open Mathri.Asinh Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1D)

/-- The word of `1`: the C entry runs the program of every mode on `|x|` below it. -/
def wAtanhAny : BitVec 64 := 0x3ff0000000000000#64

/-- The promise of `mathri_atanh_<acc>`, of the function a program computes. -/
def atanhOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => AtanhSpec64CR g
  | .p n => AtanhSpec64 g n

theorem atm_cond {x : Binary64} (h : alt64Cond wAtanhAny x) : Fin64 x ∧ |val x| < 1 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAtanhAny.toNat = 0x3ff0000000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x3ff0000000000000) (by norm_num)).1 h
  rwa [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num] at this

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes on `|x| < 1`, and keeps `±0`. -/
theorem atanh_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : AtanhSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 1 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.artanh (val x)| ≤ ulp (Real.artanh (val x)))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : AtanhSpec64 (f.runAlt64 g wAtanhAny m) p := by
  obtain ⟨hp0, hone, hnone, hnan, hzero⟩ := hf
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 1) →
      f.runAlt64 g wAtanhAny m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (atm_cond h.2) hx)]
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wAtanhAny x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wAtanhAny m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wAtanhAny x) →
      f.runAlt64 g wAtanhAny m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  have hslowW : ∀ x : Binary64, ¬ alt64Cond wAtanhAny x → f.runAlt64 g wAtanhAny m x = f.run x :=
    fun x hc => hrn x (fun h => hc h.2)
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAtanhAny x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx h1
      refine ⟨f1, e1.trans ?_⟩
      have k1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have k0 : 0 ≤ ulp (Real.artanh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      nlinarith only [k1, k0]
    · rw [hrn x hc']; exact hp0 x hx h1
  · rw [hslowW _ (by unfold alt64Cond wAtanhAny; decide)]; exact hone
  · rw [hslowW _ (by unfold alt64Cond wAtanhAny; decide)]; exact hnone
  · rw [hslow x (fun hc => hx ⟨hc.1, hc.2.le⟩)]; exact hnan x hx
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wAtanhAny x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- The program of every mode, printed as `name`. -/
def anyAtanh (name : String) : Fn1D := atmFn Log2.F64.Data.W name

theorem anyAtanh_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hx1 : |val x| < 1) :
    Fin64 ((anyAtanh name).runM m x) ∧
      |val ((anyAtanh name).runM m x) - Real.artanh (val x)| ≤ ulp (Real.artanh (val x)) := by
  unfold anyAtanh; rw [atmFn_runM]
  exact atm_spec Log2.F64.Inst.inst Log2.F64.Inst.pinst Log2.F64.AnyMode.Inst.lhOK hm hx hx1

theorem anyAtanh_zero (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h0 : val x = 0) : (anyAtanh name).runM m x = x := by
  unfold anyAtanh; rw [atmFn_runM]
  unfold atmF
  rw [sp64_absW, sp64_zero hx h0]
  norm_num

/-- `mathri_atanh_p0`, `anyAtanh` (as `mathri_atanh_p0_any`) outside round-to-nearest. -/
def atanh_p0 : AltMode64 :=
  ⟨atanh, atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh Asinh.F64.P0.Gen.atanh_p0,
    anyAtanh "mathri_atanh_p0_any", wAtanhAny,
    fun m hm => atanh_alt64_spec le_rfl Asinh.F64.P0.Gen.atanh_p0.sound (anyAtanh_spec _)
      (anyAtanh_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.AtanhInst.atanh_p0"⟩

/-- `mathri_atanh_p1`, `anyAtanh` (as `mathri_atanh_p1_any`) outside round-to-nearest. -/
def atanh_p1 : AltMode64 :=
  ⟨atanh, atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh Asinh.F64.P1.Inst.atanh_p1,
    anyAtanh "mathri_atanh_p1_any", wAtanhAny,
    fun m hm => atanh_alt64_spec (by decide) Asinh.F64.P1.Inst.atanh_p1.sound (anyAtanh_spec _)
      (anyAtanh_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.AtanhInst.atanh_p1"⟩

/-- `mathri_atanh_p2`, `anyAtanh` (as `mathri_atanh_p2_any`) outside round-to-nearest. -/
def atanh_p2 : AltMode64 :=
  ⟨atanh, atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh Asinh.F64.P2.Gen.atanh_p2,
    anyAtanh "mathri_atanh_p2_any", wAtanhAny,
    fun m hm => atanh_alt64_spec (by decide) Asinh.F64.P2.Gen.atanh_p2.sound (anyAtanh_spec _)
      (anyAtanh_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.AtanhInst.atanh_p2"⟩

/-- `mathri_atanh_p26`, `anyAtanh` (as `mathri_atanh_p26_any`) outside round-to-nearest. -/
def atanh_p26 : AltMode64 :=
  ⟨atanh, atanhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofAtanh Asinh.F64.P26.Gen.atanh_p26,
    anyAtanh "mathri_atanh_p26_any", wAtanhAny,
    fun m hm => atanh_alt64_spec (by decide) Asinh.F64.P26.Gen.atanh_p26.sound (anyAtanh_spec _)
      (anyAtanh_zero _) m hm,
    "Mathri.Asinh.F64.AnyMode.AtanhInst.atanh_p26"⟩

end Mathri.Asinh.F64.AnyMode.AtanhInst
