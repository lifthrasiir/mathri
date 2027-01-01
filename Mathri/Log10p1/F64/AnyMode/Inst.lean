/-
`mathri_log10p1_pN` with FMA outside round-to-nearest (`Mathri.AltMode64`): the program of every mode (`Mathri.Log1p.AnyMode.lpFn`,
printed as `mathri_log10p1_<acc>_any`) on the tables of the logarithm's `cr` fast path, for `|x| < 2^1000`; a larger `x`
keeps the program of the name. `mathri_log10p1_cr` is in `Mathri.Log10p1.F64.AnyMode.CrInst`, the FMA-free programs under `NoFma`.
-/
module

public import Mathri.Log1p.F64.AnyMode.Main
public import Mathri.Log10.F64.CR.FastData
public import Mathri.Log10p1.Promise
public import Mathri.Log10p1.F64.P0.Gen
public import Mathri.Log10p1.F64.P4.Gen
public import Mathri.Log10p1.F64.P5.Gen
public import Mathri.Log10p1.F64.P12.Gen
public import Mathri.Log10p1.F64.P28.Gen
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Log10p1.F64.AnyMode.Inst

open Mathri.Log10p1 Mathri.Log1p.AnyMode Mathri.Log Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)

/-- The word of `2·cE`. -/
def wCE2 : Nat := Mathri.Log10.F64.CR.FastData.P.cE + 0x0010000000000000

/-- The arguments, with the rounding test or without. -/
def args (cr : Bool) : LPArgs :=
  ⟨false, Mathri.Log10.F64.CR.FastData.P, wCE2, cr, 0x0030000000000000#64, 4005659580146785381#64⟩

theorem ok (cr : Bool) : LPOK (args cr) (Real.log 10) where
  all := Mathri.Log10.F64.CR.FastData.all
  base := by simp [args]
  int := fun _ => by
    have l := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 33 ≤ 10 ^ 10 by norm_num)
    have r := Real.log_le_log (by norm_num) (show (10 : ℝ) ≤ 2 ^ 4 by norm_num)
    rw [Real.log_pow, Real.log_pow] at l
    rw [Real.log_pow] at r
    push_cast at l r
    have a := Real.log_two_gt_d9
    have b := Real.log_two_lt_d9
    refine ⟨3, rfl, .inr ⟨rfl, by linarith only [l, a]⟩, by norm_num; linarith only [r, b],
      lp_int Mathri.Log10.F64.CR.FastData.tab (by norm_num [args])⟩
  poly := ⟨_, _, _, _, _, _, _, _, _, Mathri.Log10.F64.CR.FastData.poly, by
      have := Mathri.Exp10.ln10_mem.2
      unfold Mathri.Exp10.ln10Hi at this
      push_cast at this ⊢; linarith only [this],
    fun _ => by show decodes wCE2 _ = true; decide +kernel⟩

/-- The faithful program of every mode, printed as `name`. -/
def any (name : String) : Fn1D := lpFn (args false) name

/-- `g` in the directed modes below `2^1000` and `f` elsewhere keeps `f`'s promise. -/
theorem glue {f : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (hf : Log10p1Spec64 f p)
    (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log10p1Spec64 (fun x => if alt64Cond wLpBig x then (any name).runM m x else f x) p := by
  have H : ∀ x, alt64Cond wLpBig x → _ := fun x h =>
    lpF_faithful m hm (ok false) rfl (lp_bound h).1 (lp_bound h).2
  have e : ∀ x, (any name).runM m x = lpF (args false) m x := fun x => lpFn_runM _ _ _ _
  have fin : ∀ x, alt64Cond wLpBig x → Fin64 x := fun x h => (lp_bound h).1
  refine ⟨fun x hx hl => ?_, ?_⟩
  · by_cases c : alt64Cond wLpBig x
    swap
    · simp only [ite_eq_right c]; exact hf.1 x hx hl
    simp only [ite_eq_left c, e]
    obtain ⟨ff, this⟩ := (H x c).1 hl
    refine close_mono ⟨ff, ?_⟩ hp
    rw [zpow_zero, one_mul]
    change |_ - Real.logb 10 (1 + val x)| ≤ _
    unfold Real.logb
    exact this
  · obtain ⟨hm1, hnan, hinf, hz⟩ := hf.2
    have ci : ¬alt64Cond wLpBig inf64 := by decide +kernel
    have c1 : alt64Cond wLpBig (ExecFloat.Binary.ofNatBits 0xbff0000000000000) := by
      decide +kernel
    have v1 : val (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = -1 := by
      have := (of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)).2
      simpa using this
    refine ⟨?_, fun x hx hi => ?_, ?_, fun x hx h0 => ?_⟩
    · simp only [ite_eq_left c1, e]; exact (H _ c1).2.1 v1
    · by_cases c : alt64Cond wLpBig x
      · simp only [ite_eq_left c, e]
        exact (H x c).2.2.1 (not_le.1 fun h => hx ⟨fin x c, h⟩)
      · simp only [ite_eq_right c]; exact hnan x hx hi
    · simp only [ite_eq_right ci]; exact hinf
    · by_cases c : alt64Cond wLpBig x
      · simp only [ite_eq_left c, e]; exact (H x c).2.2.2 h0
      · simp only [ite_eq_right c]; exact hz x hx h0

/-- The promise of `mathri_log10p1_<acc>`, of the function a program computes. -/
def on64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Log10p1Spec64CR g
  | .p n => Log10p1Spec64 g n

/-- A program within `2^p` ulp, `p ≥ 0`, run as the faithful `any name` outside round-to-nearest
(`Mathri.AltMode64`). -/
def altP (c : CertifiedLog10p1) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨log10p1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofLog10p1 c, any name, wLpBig,
    fun m hm => lp_alt64 (P := (Log10p1Spec64 · c.p)) c.sound
      (fun m hm => glue hp c.sound name m hm) m hm, thm⟩

/-- `mathri_log10p1_p0`, `any` (as `mathri_log10p1_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altP F64.P0.Gen.p0 (by decide) "mathri_log10p1_p0_any"
    "Mathri.Log10p1.F64.AnyMode.Inst.p0"

/-- `mathri_log10p1_p4`, `any` (as `mathri_log10p1_p4_any`) outside round-to-nearest. -/
def p4 : AltMode64 :=
  altP F64.P4.Gen.p4 (by decide) "mathri_log10p1_p4_any"
    "Mathri.Log10p1.F64.AnyMode.Inst.p4"

/-- `mathri_log10p1_p5`, `any` (as `mathri_log10p1_p5_any`) outside round-to-nearest. -/
def p5 : AltMode64 :=
  altP F64.P5.Gen.p5 (by decide) "mathri_log10p1_p5_any"
    "Mathri.Log10p1.F64.AnyMode.Inst.p5"

/-- `mathri_log10p1_p12`, `any` (as `mathri_log10p1_p12_any`) outside round-to-nearest. -/
def p12 : AltMode64 :=
  altP F64.P12.Gen.p12 (by decide) "mathri_log10p1_p12_any"
    "Mathri.Log10p1.F64.AnyMode.Inst.p12"

/-- `mathri_log10p1_p28`, `any` (as `mathri_log10p1_p28_any`) outside round-to-nearest. -/
def p28 : AltMode64 :=
  altP F64.P28.Gen.p28 (by decide) "mathri_log10p1_p28_any"
    "Mathri.Log10p1.F64.AnyMode.Inst.p28"

end Mathri.Log10p1.F64.AnyMode.Inst
