/-
`mathri_log2p1_pN` with FMA outside round-to-nearest (`Mathri.AltMode64`): the program of every mode (`Mathri.Log1p.AnyMode.lpFn`,
printed as `mathri_log2p1_<acc>_any`) on the tables of the logarithm's `cr` fast path, for `|x| < 2^1000`; a larger `x`
keeps the program of the name. `mathri_log2p1_cr` is in `Mathri.Log2p1.F64.AnyMode.CrInst`, the FMA-free programs under `NoFma`.
-/
module

public import Mathri.Log1p.F64.AnyMode.Main
public import Mathri.Log2.F64.CR.FastData
public import Mathri.Log2p1.Promise
public import Mathri.Log2p1.F64.P0.Gen
public import Mathri.Log2p1.F64.P4.Gen
public import Mathri.Log2p1.F64.P5.Gen
public import Mathri.Log2p1.F64.P12.Gen
public import Mathri.Log2p1.F64.P28.Gen
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2p1.F64.AnyMode.Inst

open Mathri.Log2p1 Mathri.Log1p.AnyMode Mathri.Log Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)

/-- The word of `2·cE`. -/
def wCE2 : Nat := Mathri.Log2.F64.CR.FastData.P.cE + 0x0010000000000000

/-- The arguments, with the rounding test or without. -/
def args (cr : Bool) : LPArgs :=
  ⟨false, Mathri.Log2.F64.CR.FastData.P, wCE2, cr, 0x0010000000000000#64, 13306513097844322492#64⟩

theorem ok (cr : Bool) : LPOK (args cr) (Real.log 2) where
  all := Mathri.Log2.F64.CR.FastData.all
  base := by simp [args]
  int := fun _ => by
    refine ⟨1, rfl, .inl rfl, ?_, lp_int Mathri.Log2.F64.CR.FastData.tab (by norm_num [args])⟩
    have := Real.log_two_lt_d9
    norm_num
    linarith only [this]
  poly := ⟨_, _, _, _, _, _, _, _, _, Mathri.Log2.F64.CR.FastData.poly, by
      have := Mathri.Real.log2_lt
      push_cast; linarith only [this],
    fun _ => by show decodes wCE2 _ = true; decide +kernel⟩

/-- The faithful program of every mode, printed as `name`. -/
def any (name : String) : Fn1D := lpFn (args false) name

/-- `g` in the directed modes below `2^1000` and `f` elsewhere keeps `f`'s promise. -/
theorem glue {f : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (hf : Log2p1Spec64 f p)
    (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log2p1Spec64 (fun x => if alt64Cond wLpBig x then (any name).runM m x else f x) p := by
  have H : ∀ x, alt64Cond wLpBig x → _ := fun x h =>
    lpF_faithful m hm (ok false) rfl (lp_bound h).1 (lp_bound h).2
  have e : ∀ x, (any name).runM m x = lpF (args false) m x := fun x => lpFn_runM _ _ _ _
  have fin : ∀ x, alt64Cond wLpBig x → Fin64 x := fun x h => (lp_bound h).1
  refine ⟨fun x hx hl h0 => ?_, ?_⟩
  · by_cases c : alt64Cond wLpBig x
    swap
    · simp only [ite_eq_right c]; exact hf.1 x hx hl h0
    simp only [ite_eq_left c, e]
    obtain ⟨ff, this⟩ := (H x c).1 hl
    refine close_mono ⟨ff, ?_⟩ hp
    rw [zpow_zero, one_mul]
    change |_ - Real.logb 2 (1 + val x)| ≤ _
    unfold Real.logb
    exact this
  · obtain ⟨hz, hm1, hlt, hnan, hinf, hninf⟩ := hf.2
    have ci : ¬alt64Cond wLpBig inf64 := by decide +kernel
    have cn : ¬alt64Cond wLpBig ninf64 := by decide +kernel
    have cnan : ∀ x, ExecFloat.Binary.isNaN x = true → ¬alt64Cond wLpBig x := fun x h c => by
      have := fin x c
      have n : ExecFloat.Binary.isNaN x = false :=
        Formats.BinaryInterchange.Model.isNaN_eq_false_of_isFinite_eq_true _ this
      rw [n] at h; exact Bool.false_ne_true h
    refine ⟨fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x h => ?_, ?_, ?_⟩
    · by_cases c : alt64Cond wLpBig x
      · simp only [ite_eq_left c, e]; exact (H x c).2.2.2 h0
      · simp only [ite_eq_right c]; exact hz x hx h0
    · by_cases c : alt64Cond wLpBig x
      · simp only [ite_eq_left c, e]; exact (H x c).2.1 h1
      · simp only [ite_eq_right c]; exact hm1 x hx h1
    · by_cases c : alt64Cond wLpBig x
      · simp only [ite_eq_left c, e]; exact (H x c).2.2.1 h1
      · simp only [ite_eq_right c]; exact hlt x hx h1
    · simp only [ite_eq_right (cnan x h)]; exact hnan x h
    · simp only [ite_eq_right ci]; exact hinf
    · simp only [ite_eq_right cn]; exact hninf

/-- The promise of `mathri_log2p1_<acc>`, of the function a program computes. -/
def on64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Log2p1Spec64CR g
  | .p n => Log2p1Spec64 g n

/-- A program within `2^p` ulp, `p ≥ 0`, run as the faithful `any name` outside round-to-nearest
(`Mathri.AltMode64`). -/
def altP (c : CertifiedLog2p1) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨log2p1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofLog2p1 c, any name, wLpBig,
    fun m hm => lp_alt64 (P := (Log2p1Spec64 · c.p)) c.sound
      (fun m hm => glue hp c.sound name m hm) m hm, thm⟩

/-- `mathri_log2p1_p0`, `any` (as `mathri_log2p1_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altP F64.P0.Gen.p0 (by decide) "mathri_log2p1_p0_any"
    "Mathri.Log2p1.F64.AnyMode.Inst.p0"

/-- `mathri_log2p1_p4`, `any` (as `mathri_log2p1_p4_any`) outside round-to-nearest. -/
def p4 : AltMode64 :=
  altP F64.P4.Gen.p4 (by decide) "mathri_log2p1_p4_any"
    "Mathri.Log2p1.F64.AnyMode.Inst.p4"

/-- `mathri_log2p1_p5`, `any` (as `mathri_log2p1_p5_any`) outside round-to-nearest. -/
def p5 : AltMode64 :=
  altP F64.P5.Gen.p5 (by decide) "mathri_log2p1_p5_any"
    "Mathri.Log2p1.F64.AnyMode.Inst.p5"

/-- `mathri_log2p1_p12`, `any` (as `mathri_log2p1_p12_any`) outside round-to-nearest. -/
def p12 : AltMode64 :=
  altP F64.P12.Gen.p12 (by decide) "mathri_log2p1_p12_any"
    "Mathri.Log2p1.F64.AnyMode.Inst.p12"

/-- `mathri_log2p1_p28`, `any` (as `mathri_log2p1_p28_any`) outside round-to-nearest. -/
def p28 : AltMode64 :=
  altP F64.P28.Gen.p28 (by decide) "mathri_log2p1_p28_any"
    "Mathri.Log2p1.F64.AnyMode.Inst.p28"

end Mathri.Log2p1.F64.AnyMode.Inst
