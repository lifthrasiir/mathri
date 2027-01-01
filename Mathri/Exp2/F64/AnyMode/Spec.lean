/-
The binary64 `exp2` programs run as `Mathri.AltMode64`: in round-to-nearest the program itself;
in round-down, round-up and round-toward-zero, on `|x| < 1000` (read off the word, which also
excludes NaN and ±∞), the program of every mode, faithful (`anyFast_spec`); elsewhere the program
itself in round-to-nearest, which keeps the ends of `Exp2SpecEnds64` (`exp2_alt64_spec`).
-/
module

public import Mathri.Exp2.Promise
public import Mathri.Exp2.F64.AnyMode.Fn
public import Mathri.F64.UlpPow
public import Mathri.Promise.Alt64
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The promise of `mathri_exp2_<acc>`, of the function a program computes. -/
def exp2On64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Exp2Spec64CR g
  | .p n => Exp2Spec64 g n

private theorem wordAbs_any : wordAbs 0x408f400000000000 = 1000 := by unfold wordAbs; norm_num

theorem any_cond {x : Binary64} (h : alt64Cond wAny x) : Fin64 x ∧ |val x| < 1000 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAny.toNat = 0x408f400000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x408f400000000000) (by norm_num)).1 h
  rwa [wordAbs_any] at this

/-- **Within `2^p` ulp in every mode of C**: `f` keeps it in round-to-nearest and `g`
in the directed modes on `|x| < 1000`. -/
theorem exp2_alt64_specP {f g : Fn1D} {p : ℤ} (hf : Exp2Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 1000 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (2 : ℝ) ^ val x| ≤ 2 ^ p * ulp ((2 : ℝ) ^ val x))
    (m : Mode) (hm : m.InC) : Exp2Spec64 (f.runAlt64 g wAny m) p := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hf
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 1000) → f.runAlt64 g wAny m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (any_cond h.2) hx)]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : m ≠ .nearest ∧ alt64Cond wAny x
    · have he : f.runAlt64 g wAny m x = g.runM m x := by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]
      have hd : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h | h
        · exact absurd h hc.1
        · exact h
      rw [he]
      exact hg m hd x hx (any_cond hc.2).2
    · have he : f.runAlt64 g wAny m x = f.run x := by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
      rw [he]
      exact hp0 x hx h1024
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).2, h])]; exact hhi x hx h
  · rw [hslow x (fun hc => by linarith only [(abs_lt.1 hc.2).1, h])]; exact hlo x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes on `|x| < 1000`. -/
theorem exp2_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : Exp2Spec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 1000 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x))
    (m : Mode) (hm : m.InC) : Exp2Spec64 (f.runAlt64 g wAny m) p :=
  exp2_alt64_specP hf (fun m hm x hx h => (hg m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) m hm

/-- A program of `exp2` within `2^p` ulp, run as `g`, which keeps it as well, outside round-to-nearest on
`|x| < 1000` (`Mathri.AltMode64`). -/
def altExp2P (c : CertifiedExp2) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 1000 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (2 : ℝ) ^ val x| ≤ 2 ^ c.p * ulp ((2 : ℝ) ^ val x))
    (thm : String) : AltMode64 :=
  ⟨exp2, exp2On64, fun _ a => by cases a <;> exact Iff.rfl, ofExp2 c, g, wAny,
    fun m hm => exp2_alt64_specP c.sound hg m hm, thm⟩

/-- A program of `exp2` within `2^p` ulp, `p ≥ 0`, run as `g` outside round-to-nearest on
`|x| < 1000` (`Mathri.AltMode64`). -/
def altExp2 (c : CertifiedExp2) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 1000 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x))
    (thm : String) : AltMode64 :=
  altExp2P c g (fun m hm x hx h => (hg m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) thm

end Mathri.Exp2
