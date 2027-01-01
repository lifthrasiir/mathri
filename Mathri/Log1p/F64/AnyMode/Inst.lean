/-
`mathri_log1p_pN` with FMA outside round-to-nearest (`Mathri.AltMode64`): the program of every mode (`Mathri.Log1p.AnyMode.lpFn`,
printed as `mathri_log1p_<acc>_any`) on the tables of the logarithm's `cr` fast path, for `|x| < 2^1000`; a larger `x`
keeps the program of the name. `mathri_log1p_cr` is in `Mathri.Log1p.F64.AnyMode.CrInst`, the FMA-free programs under `NoFma`.
-/
module

public import Mathri.Promise.AltSplit
public import Mathri.Log1p.F64.AnyMode.Main
public import Mathri.Log1p.F64.AnyMode.Spmd
public import Mathri.Log.F64.CR.FastData
public import Mathri.Log1p.Promise
public import Mathri.Log1p.F64.P0.Gen
public import Mathri.Log1p.F64.P4.Gen
public import Mathri.Log1p.F64.P12.Gen
public import Mathri.Log1p.F64.P28.Gen

@[expose] public section

namespace Mathri.Log1p.F64.AnyMode.Inst

open Mathri.Log1p Mathri.Log1p.AnyMode Mathri.Log Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)

/-- The word of `2·cE`. -/
def wCE2 : Nat := Mathri.Log.F64.CR.FastData.P.cE + 0x0010000000000000

/-- The arguments, with the rounding test or without. -/
def args (cr : Bool) : LPArgs :=
  ⟨true, Mathri.Log.F64.CR.FastData.P, wCE2, cr, 0#64, 0#64⟩

theorem ok (cr : Bool) : LPOK (args cr) 1 where
  all := Mathri.Log.F64.CR.FastData.all
  base := fun _ => rfl
  int := by simp [args]
  poly := ⟨_, _, _, _, _, _, _, _, _, Mathri.Log.F64.CR.FastData.poly, by norm_num,
    fun _ => by show decodes wCE2 _ = true; decide +kernel⟩

/-- The faithful program of every mode, printed as `name`. -/
def any (name : String) : Fn1D := lpFn (args false) name

/-- `g` in the directed modes below `2^1000` and `f` elsewhere keeps `f`'s promise. -/
theorem glue {f : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (hf : Log1pSpec64 f p)
    (name : String) (m : Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log1pSpec64 (fun x => if alt64Cond wLpBig x then (any name).runM m x else f x) p := by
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
    rw [div_one] at this
    exact this
  · obtain ⟨hinf, hm1, hnan, hz⟩ := hf.2
    have ci : ¬alt64Cond wLpBig inf64 := by decide +kernel
    have c1 : alt64Cond wLpBig (ExecFloat.Binary.ofNatBits 0xbff0000000000000) := by
      decide +kernel
    have v1 : val (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = -1 := by
      have := (of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)).2
      simpa using this
    refine ⟨?_, ?_, fun x hx hi => ?_, fun x hx h0 => ?_⟩
    · simp only [ite_eq_right ci]; exact hinf
    · simp only [ite_eq_left c1, e]; exact (H _ c1).2.1 v1
    · by_cases c : alt64Cond wLpBig x
      · simp only [ite_eq_left c, e]
        exact (H x c).2.2.1 (not_le.1 fun h => hx ⟨fin x c, h⟩)
      · simp only [ite_eq_right c]; exact hnan x hx hi
    · by_cases c : alt64Cond wLpBig x
      · simp only [ite_eq_left c, e]; exact (H x c).2.2.2 h0
      · simp only [ite_eq_right c]; exact hz x hx h0

/-- The promise of `mathri_log1p_<acc>`, of the function a program computes. -/
def on64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Log1pSpec64CR g
  | .p n => Log1pSpec64 g n

/-- A program within `2^p` ulp, `p ≥ 0`, run as the faithful `any name` outside round-to-nearest
(`Mathri.AltMode64`). -/
def altP (c : CertifiedLog1p) (hp : 0 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨log1p, on64, fun _ a => by cases a <;> exact Iff.rfl, ofLog1p c, any name, wLpBig,
    fun m hm => lp_alt64 (P := (Log1pSpec64 · c.p)) c.sound
      (fun m hm => glue hp c.sound name m hm) m hm, thm⟩

/-- `mathri_log1p_p0`, `any` (as `mathri_log1p_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altP F64.P0.Gen.p0 (by decide) "mathri_log1p_p0_any"
    "Mathri.Log1p.F64.AnyMode.Inst.p0"

/-- `mathri_log1p_p4`, `any` (as `mathri_log1p_p4_any`) outside round-to-nearest. -/
def p4 : AltMode64 :=
  altP F64.P4.Gen.p4 (by decide) "mathri_log1p_p4_any"
    "Mathri.Log1p.F64.AnyMode.Inst.p4"

/-- `mathri_log1p_p12`, `any` (as `mathri_log1p_p12_any`) outside round-to-nearest. -/
def p12 : AltMode64 :=
  altP F64.P12.Gen.p12 (by decide) "mathri_log1p_p12_any"
    "Mathri.Log1p.F64.AnyMode.Inst.p12"

/-- `mathri_log1p_p28`, `any` (as `mathri_log1p_p28_any`) outside round-to-nearest. -/
def p28 : AltMode64 :=
  altP F64.P28.Gen.log1p_p28 (by decide) "mathri_log1p_p28_any"
    "Mathri.Log1p.F64.AnyMode.Inst.p28"

/-- `a`, whose program of the caller's mode is `any name`, with the form of `any name` for SPMD code. -/
def split (a : AltMode64) (name : String) (h : a.alt = any name) : AltSplit :=
  ⟨a, lpSFn (args false) name, fun m x => by rw [h]; exact lpSFn_runM rfl m name x⟩

/-- The tiers, each with its SPMD form. -/
def splits : List AltSplit :=
  [split p0 "mathri_log1p_p0_any" rfl, split p4 "mathri_log1p_p4_any" rfl,
    split p12 "mathri_log1p_p12_any" rfl, split p28 "mathri_log1p_p28_any" rfl]

end Mathri.Log1p.F64.AnyMode.Inst
