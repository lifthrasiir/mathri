/-
The binary64 `exp10` programs run as `Mathri.AltMode64`: in round-to-nearest the program itself;
in round-down, round-up and round-toward-zero, on `|x| < 300` (read off the word, which also
excludes NaN and ±∞), the program of every mode, faithful (`e10Any_spec`); elsewhere the program
itself in round-to-nearest, which keeps the ends of `Exp10SpecEnds64` (`exp10_alt64_spec`).
-/
module

public import Mathri.Exp10.Promise
public import Mathri.Exp10.F64.AnyMode.Fn
public import Mathri.F64.UlpPow
public import Mathri.Promise.Alt64
import Mathri.Exp10m1.Real
import Mathri.Real.Exp2
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The promise of `mathri_exp10_<acc>`, of the function a program computes. -/
def exp10On64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Exp10Spec64CR g
  | .p n => Exp10Spec64 g n

/-- `log 10 < 2.303` and `log 2 > 0.6931`, for the ends. -/
private theorem logs : Real.log 10 < 2303 / 1000 ∧ 6931 / 10000 < Real.log 2 := by
  have h1 := Mathri.Exp10m1.ln10_mem.2
  unfold Mathri.Exp10m1.ln10Hi Mathri.Exp10m1.l10N Mathri.Real.ln2N256 Mathri.Exp10m1.l54N at h1
  have h2 := Mathri.Real.ln2_mem.1
  unfold Mathri.Real.ln2Lo at h2
  push_cast at h1 h2
  constructor <;> linarith

private theorem wordAbs_e10Any : wordAbs 0x4072c00000000000 = 300 := by unfold wordAbs; norm_num

theorem e10Any_cond {x : Binary64} (h : alt64Cond wExp10Any x) : Fin64 x ∧ |val x| < 300 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wExp10Any.toNat = 0x4072c00000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4072c00000000000) (by norm_num)).1 h
  rwa [wordAbs_e10Any] at this

/-- **Within `2^p` ulp in every mode of C**: `f` keeps it in round-to-nearest and `g`
in the directed modes on `|x| < 300`. -/
theorem exp10_alt64_specP {f g : Fn1D} {p : ℤ} (hf : Exp10Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 300 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (10 : ℝ) ^ val x| ≤ 2 ^ p * ulp ((10 : ℝ) ^ val x))
    (m : Mode) (hm : m.InC) : Exp10Spec64 (f.runAlt64 g wExp10Any m) p := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hf
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 300) → f.runAlt64 g wExp10Any m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (e10Any_cond h.2) hx)]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : m ≠ .nearest ∧ alt64Cond wExp10Any x
    · have he : f.runAlt64 g wExp10Any m x = g.runM m x := by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]
      have hd : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h | h
        · exact absurd h hc.1
        · exact h
      rw [he]
      exact hg m hd x hx (e10Any_cond hc.2).2
    · have he : f.runAlt64 g wExp10Any m x = f.run x := by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
      rw [he]
      exact hp0 x hx h1024
  · rw [hslow x (fun hc => by
      obtain ⟨h10, h2⟩ := logs
      have : val x * Real.log 10 ≤ 300 * Real.log 10 :=
        mul_le_mul_of_nonneg_right (abs_lt.1 hc.2).2.le (Real.log_pos (by norm_num)).le
      linarith only [this, h, h10, h2])]; exact hhi x hx h
  · rw [hslow x (fun hc => by
      obtain ⟨h10, h2⟩ := logs
      have : -300 * Real.log 10 ≤ val x * Real.log 10 :=
        mul_le_mul_of_nonneg_right (by linarith only [(abs_lt.1 hc.2).1]) (Real.log_pos (by norm_num)).le
      linarith only [this, h, h10, h2])]; exact hlo x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes on `|x| < 300`. -/
theorem exp10_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : Exp10Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 300 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (10 : ℝ) ^ val x| ≤ ulp ((10 : ℝ) ^ val x))
    (m : Mode) (hm : m.InC) : Exp10Spec64 (f.runAlt64 g wExp10Any m) p :=
  exp10_alt64_specP hf (fun m hm x hx h => (hg m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) m hm

/-- A program of `exp10` within `2^p` ulp, run as `g`, which keeps it as well, outside round-to-nearest on
`|x| < 300` (`Mathri.AltMode64`). -/
def altExp10P (c : CertifiedExp10) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 300 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (10 : ℝ) ^ val x| ≤ 2 ^ c.p * ulp ((10 : ℝ) ^ val x))
    (thm : String) : AltMode64 :=
  ⟨exp10, exp10On64, fun _ a => by cases a <;> exact Iff.rfl, ofExp10 c, g, wExp10Any,
    fun m hm => exp10_alt64_specP c.sound hg m hm, thm⟩

/-- A program of `exp10` within `2^p` ulp, `p ≥ 0`, run as `g` outside round-to-nearest on
`|x| < 300` (`Mathri.AltMode64`). -/
def altExp10 (c : CertifiedExp10) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 300 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (10 : ℝ) ^ val x| ≤ ulp ((10 : ℝ) ^ val x))
    (thm : String) : AltMode64 :=
  altExp10P c g (fun m hm x hx h => (hg m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) thm

end Mathri.Exp10
