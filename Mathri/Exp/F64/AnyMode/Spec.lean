/-
The binary64 `exp` programs run as `Mathri.AltMode64`: in round-to-nearest the program itself;
in round-down, round-up and round-toward-zero, on `|x| < 690` (read off the word, which also
excludes NaN and ±∞), the program of every mode, faithful (`expAny_spec`); elsewhere the program
itself in round-to-nearest, which keeps the ends of `ExpSpecEnds64` (`exp_alt64_spec`).
-/
module

public import Mathri.Exp.Promise
public import Mathri.Exp.F64.AnyMode.Fn
public import Mathri.F64.UlpPow
public import Mathri.Promise.Alt64
import Mathri.Exp.F64.AnyMode.Red
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The promise of `mathri_exp_<acc>`, of the function a program computes. -/
def expOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => ExpSpec64CR g
  | .p n => ExpSpec64 g n

private theorem wordAbs_expAny : wordAbs 0x4085900000000000 = 690 := by unfold wordAbs; norm_num

theorem expAny_cond {x : Binary64} (h : alt64Cond wExpAny x) : Fin64 x ∧ |val x| < 690 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wExpAny.toNat = 0x4085900000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4085900000000000) (by norm_num)).1 h
  rwa [wordAbs_expAny] at this

/-- **Within `2^p` ulp in every mode of C**: `f` keeps it in round-to-nearest and `g`
in the directed modes on `|x| < 690`. -/
theorem exp_alt64_specP {f g : Fn1D} {p : ℤ} (hf : ExpSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 690 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.exp (val x)| ≤ 2 ^ p * ulp (Real.exp (val x)))
    (m : Mode) (hm : m.InC) : ExpSpec64 (f.runAlt64 g wExpAny m) p := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hf
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 690) → f.runAlt64 g wExpAny m x = f.run x := by
    intro x hx
    unfold Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd (expAny_cond h.2) hx)]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases hc : m ≠ .nearest ∧ alt64Cond wExpAny x
    · have he : f.runAlt64 g wExpAny m x = g.runM m x := by unfold Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd hc h)]
      have hd : m = .down ∨ m = .up ∨ m = .towardZero := by
        rcases hm with h | h
        · exact absurd h hc.1
        · exact h
      rw [he]
      exact hg m hd x hx (expAny_cond hc.2).2
    · have he : f.runAlt64 g wExpAny m x = f.run x := by unfold Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd h hc)]
      rw [he]
      exact hp0 x hx h1024
  · rw [hslow x (fun hc => by
      obtain ⟨hl1, -⟩ := lg_bounds; linarith only [(abs_lt.1 hc.2).2, h, hl1])]; exact hhi x hx h
  · rw [hslow x (fun hc => by
      obtain ⟨hl1, -⟩ := lg_bounds; linarith only [(abs_lt.1 hc.2).1, h, hl1])]; exact hlo x hx h
  · rw [hslow x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslow inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **Within `2^p` ulp in every mode of C**, for `p ≥ 0`: `f` keeps it in round-to-nearest and `g`
is faithful in the directed modes on `|x| < 690`. -/
theorem exp_alt64_spec {f g : Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : ExpSpec64 f.run p)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 690 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.exp (val x)| ≤ ulp (Real.exp (val x)))
    (m : Mode) (hm : m.InC) : ExpSpec64 (f.runAlt64 g wExpAny m) p :=
  exp_alt64_specP hf (fun m hm x hx h => (hg m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) m hm

/-- A program of `exp` within `2^p` ulp, run as `g`, which keeps it as well, outside round-to-nearest on
`|x| < 690` (`Mathri.AltMode64`). -/
def altExpP (c : CertifiedExp) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 690 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.exp (val x)| ≤ 2 ^ c.p * ulp (Real.exp (val x)))
    (thm : String) : AltMode64 :=
  ⟨exp, expOn64, fun _ a => by cases a <;> exact Iff.rfl, ofExp c, g, wExpAny,
    fun m hm => exp_alt64_specP c.sound hg m hm, thm⟩

/-- A program of `exp` within `2^p` ulp, `p ≥ 0`, run as `g` outside round-to-nearest on
`|x| < 690` (`Mathri.AltMode64`). -/
def altExp (c : CertifiedExp) (hp : 0 ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x →
      |val x| < 690 →
      Fin64 (g.runM m x) ∧ |val (g.runM m x) - Real.exp (val x)| ≤ ulp (Real.exp (val x)))
    (thm : String) : AltMode64 :=
  altExpP c g (fun m hm x hx h => (hg m hm x hx h).imp_right fun e => e.trans (ulp_le_two_pow hp _)) thm

end Mathri.Exp
