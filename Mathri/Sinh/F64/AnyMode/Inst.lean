/-
`mathri_cosh_p0` and `mathri_sinh_p0` outside round-to-nearest (`Mathri.AltMode64`): in
round-down, round-up and round-toward-zero, on `|x| < 700` (read off the word, which also excludes NaN and ±∞), the program
of every mode (`Mathri.Sinh.chaFn` and `Mathri.Sinh.shaFn`, printed as `mathri_cosh_p0_any` and
`mathri_sinh_p0_any`), faithful (`cha_spec`, `sha_spec`; `sinh` keeps `±0`);
elsewhere `p0`'s program in round-to-nearest, which keeps the ends of `CoshEnds64` and
`SinhEnds64`. With FMA only: the program of every mode needs it.
-/
module

public import Mathri.Sinh.F64.AnyMode.Fn
public import Mathri.Sinh.F64.AnyMode.SinhFn
public import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.Promise
public import Mathri.Promise.Alt64
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Sinh.F64.AnyMode.SinhPath
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.Inst

open Mathri.Sinh Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1D)

set_option exponentiation.threshold 2000

/-- The promise of `mathri_cosh_<acc>`, of the function a program computes. -/
def coshOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => CoshSpec64CR g
  | .p n => CoshSpec64 g n

private theorem wordAbs_cha : wordAbs 0x4085e00000000000 = 700 := by unfold wordAbs; norm_num

theorem cha_cond {x : Binary64} (h : alt64Cond wCoshAny x) : Fin64 x ∧ |val x| < 700 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wCoshAny.toNat = 0x4085e00000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4085e00000000000) (by norm_num)).1 h
  rwa [wordAbs_cha] at this

/-- `cosh 700 < 2^1024`. -/
private theorem cosh_lt {t : ℝ} (ht : |t| < 700) : Real.cosh t < 2 ^ 1024 := by
  rw [← Real.cosh_abs]
  have h1 : Real.cosh |t| ≤ Real.exp |t| := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -|t| ≤ |t| by linarith only [abs_nonneg t])
    linarith only [this]
  have h2 : Real.exp |t| < Real.exp (1024 * Real.log 2) := Real.exp_lt_exp.2 (by
    have := Real.log_two_gt_d9; norm_num at this; linarith only [this, ht])
  have h3 : Real.exp (1024 * Real.log 2) = 2 ^ 1024 := by
    rw [← Real.log_rpow (by norm_num), Real.exp_log (by positivity)]; norm_num
  linarith only [h1, h2, h3]

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes on `|x| < 700`. -/
theorem cosh_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : CoshSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 700 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)))
    (m : Mode) (hm : m.InC) : CoshSpec64 (f.runAlt64 g wCoshAny m) p := by
  obtain ⟨hp0, hbig, hnan, hinf, hninf⟩ := hf
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 700) →
      f.runAlt64 g wCoshAny m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (cha_cond h.2) hx)]
  refine ⟨fun x hx hc => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wCoshAny x
    · have he : f.runAlt64 g wCoshAny m x = g.runM m x := by
        unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc' h)]
      have hd : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h | h
        · exact absurd h hc'.1
        · exact h
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx (cha_cond hc'.2).2
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.cosh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      nlinarith only [h1, h0]
    · have he : f.runAlt64 g wCoshAny m x = f.run x := by
        unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc')]
      rw [he]
      exact hp0 x hx hc
  · rw [hslow x (fun hc => by have := cosh_lt hc.2; linarith only [this, h])]; exact hbig x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- The program of every mode, printed as `name`. -/
def anyCosh (name : String) : Fn1D := chaFn Mathri.Exp.F64.Inst.E name

theorem anyCosh_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 ((anyCosh name).runM m x) ∧
      |val ((anyCosh name).runM m x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) := by
  unfold anyCosh; rw [chaFn_runM]; exact cha_spec Mathri.Exp.F64.Inst.inst hm hx hxa

/-- `mathri_cosh_p0`, `anyCosh` (as `mathri_cosh_p0_any`) outside round-to-nearest. -/
def cosh_p0 : AltMode64 :=
  ⟨cosh, coshOn64, fun _ a => by cases a <;> exact Iff.rfl, ofCosh Sinh.F64.Inst.cosh_p0,
    anyCosh "mathri_cosh_p0_any", wCoshAny,
    fun m hm => cosh_alt64_spec le_rfl Sinh.F64.Inst.cosh_p0.sound (anyCosh_spec _) m hm,
    "Mathri.Sinh.F64.AnyMode.Inst.cosh_p0"⟩

/-! ## sinh -/

/-- The promise of `mathri_sinh_<acc>`, of the function a program computes. -/
def sinhOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => SinhSpec64CR g
  | .p n => SinhSpec64 g n

/-- `|sinh t| < 2^1024` for `|t| < 700`. -/
private theorem sinh_lt {t : ℝ} (ht : |t| < 700) : |Real.sinh t| < 2 ^ 1024 := by
  have h1 : |Real.sinh t| ≤ Real.cosh t := by
    rw [abs_le, Real.sinh_eq, Real.cosh_eq]
    have := Real.exp_pos t
    have := Real.exp_pos (-t)
    constructor <;> linarith only [‹0 < Real.exp t›, ‹0 < Real.exp (-t)›]
  linarith only [h1, cosh_lt ht]

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes on `|x| < 700`, and keeps `±0`. -/
theorem sinh_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : SinhSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 700 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)))
    (hz : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      val x = 0 → g.runM m x = x)
    (m : Mode) (hm : m.InC) : SinhSpec64 (f.runAlt64 g wCoshAny m) p := by
  obtain ⟨hp0, hbig, hsmall, hinf, hninf, hnan, hzero⟩ := hf
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 700) →
      f.runAlt64 g wCoshAny m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (cha_cond h.2) hx)]
  have hdir : ∀ x, m ≠ .nearest ∧ alt64Cond wCoshAny x →
      (m = .down ∨ m = .up ∨ m = .towardZero) ∧ f.runAlt64 g wCoshAny m x = g.runM m x :=
    fun x hc => ⟨by rcases hm with h | h; exact absurd h hc.1; exact h,
      by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]⟩
  have hrn : ∀ x, ¬ (m ≠ .nearest ∧ alt64Cond wCoshAny x) → f.runAlt64 g wCoshAny m x = f.run x :=
    fun x hc => by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
  refine ⟨fun x hx hc => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h0 => ?_⟩
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wCoshAny x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]
      obtain ⟨f1, e1⟩ := hg m hd x hx (cha_cond hc'.2).2
      refine ⟨f1, e1.trans ?_⟩
      have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
      have h0 : 0 ≤ ulp (Real.sinh (val x)) :=
        le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
      nlinarith only [h1, h0]
    · rw [hrn x hc']; exact hp0 x hx hc
  · rw [hslow x (fun hc => by
      have h1 := sinh_lt hc.2; have h2 := le_abs_self (Real.sinh (val x))
      linarith only [h1, h2, h])]
    exact hbig x hx h
  · rw [hslow x (fun hc => by
      have h1 := sinh_lt hc.2; have h2 := neg_abs_le (Real.sinh (val x))
      linarith only [h1, h2, h])]
    exact hsmall x hx h
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · by_cases hc' : m ≠ .nearest ∧ alt64Cond wCoshAny x
    · obtain ⟨hd, he⟩ := hdir x hc'
      rw [he]; exact hz m hd x hx h0
    · rw [hrn x hc']; exact hzero x hx h0

/-- The program of every mode, printed as `name`. -/
def anySinh (name : String) : Fn1D := shaFn Mathri.Exp.F64.Inst.E name

theorem anySinh_spec (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 ((anySinh name).runM m x) ∧
      |val ((anySinh name).runM m x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  unfold anySinh; rw [shaFn_runM]; exact sha_spec Mathri.Exp.F64.Inst.inst hm hx hxa

theorem anySinh_zero (name : String) (m : Mode) (_ : m = .down ∨ m = .up ∨ m = .towardZero)
    (x : Binary64) (hx : Fin64 x) (h0 : val x = 0) : (anySinh name).runM m x = x := by
  unfold anySinh; rw [shaFn_runM]
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    by_contra h; exact (val_word_sign x hx).2.2.1 h h0
  unfold shaF
  dsimp only
  rw [ite_eq_left (by simp only [wAbsMask]; rw [word64_abs_toNat, hw]; decide)]

/-- `mathri_sinh_p0`, `anySinh` (as `mathri_sinh_p0_any`) outside round-to-nearest. -/
def sinh_p0 : AltMode64 :=
  ⟨sinh, sinhOn64, fun _ a => by cases a <;> exact Iff.rfl, ofSinh Sinh.F64.Inst.sinh_p0,
    anySinh "mathri_sinh_p0_any", wCoshAny,
    fun m hm => sinh_alt64_spec le_rfl Sinh.F64.Inst.sinh_p0.sound (anySinh_spec _)
      (anySinh_zero _) m hm,
    "Mathri.Sinh.F64.AnyMode.Inst.sinh_p0"⟩

end Mathri.Sinh.F64.AnyMode.Inst
