/-
Outside round-to-nearest the FMA-free `mathri_atan2f_pN` tries the same two rounded ends as
`atan2f_cr`. Where the test cannot decide, `TryMode` uses the ordinary pN program.
-/
module

public import Mathri.Promise.Try
public import Mathri.Atan2.Promise
public import Mathri.Atan2.F32.AnyMode.CrFn
public import Mathri.Atan2.F32.P0.NoFma.Row
public import Mathri.Atan2.F32.P12.NoFma.Row
public import Mathri.Atan2.F32.P13.NoFma
import Mathri.F32.Class
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Atan2.Any

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf nan32)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The same Ziv test as in the directed CR program. -/
def pnFn (nf : Bool) (name : String) : Fn2 := crFn nf false name

def pnM (nf : Bool) (m : Mode) (y x : Binary32) : Binary32 := crM nf m false y x

theorem pnFn_runM (nf : Bool) (m : Mode) (name : String) (y x : Binary32) :
    (pnFn nf name).runM m y x = pnM nf m y x :=
  crFn_runM nf false m name y x

/-- **The faithful program** is NaN, or on finite nonzero `y`, `x` a finite result within an ulp of
`atan2(y, x)`. -/
theorem pn_spec (nf : Bool) (m : Mode) (y x : Binary32) :
    ExecFloat.Binary.isNaN (pnM nf m y x) = true ∨
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧ F32.Fin32 (pnM nf m y x) ∧
        |F32.val (pnM nf m y x) - atan2R (F32.val y) (F32.val x)| ≤
          F32.ulp (atan2R (F32.val y) (F32.val x)) :=
  cr_faithful nf false m y x

/-- On NaN, zeros and infinities a patched program is the program under it. -/
private theorem ends_patch {f g : Binary32 → Binary32 → Binary32} (hf : Atan2Ends32 f)
    (h : ∀ y x, ¬(F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0) → g y x = f y x) :
    Atan2Ends32 g := by
  have nf : ∀ z : Binary32, ExecFloat.Binary.isNaN z = true → ¬F32.Fin32 z := fun z hz f =>
    Bool.false_ne_true ((Mathri.F32.not_nan_of_fin f).symm.trans hz)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨fun y x c => ?_, fun y x a b c => ?_, fun y x a b c d => ?_, fun y x a b c => ?_,
    fun y x a b => ?_⟩
  · rw [h y x fun d => c.elim (fun n => nf y n d.1) fun n => nf x n d.2.1]
    exact h1 y x c
  · rw [h y x fun d => d.2.2.1 b]; exact h2 y x a b c
  · rw [h y x fun e => e.2.2.2 d]; exact h3 y x a b c d
  · rw [h y x fun d => Bool.false_ne_true (c.1.symm.trans d.2.1)]; exact h4 y x a b c
  · rw [h y x fun d => Bool.false_ne_true (a.1.symm.trans d.1)]; exact h5 y x a b

/-- A `_pN` program of `atan2f` with the faithful program outside round-to-nearest. -/
def tryAtan2f (c : CertifiedAtan2f) (hp : 0 ≤ c.p) (nf : Bool) (name thm : String) :
    TryMode where
  F := Atan2.atan2f
  onRun f _ a := atan2fOn (fun y x => f (y, x)) a
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofAtan2f c
  alt := pnFn nf name
  anyMode m _ := by
    change Atan2Spec32 (fun y x => if m ≠ .nearest ∧
      ExecFloat.Binary.isNaN ((pnFn nf name).runM m y x) = false
      then (pnFn nf name).runM m y x else c.fn.run y x) c.p
    refine ⟨fun y x hy hx y0 x0 => ?_, ends_patch c.sound.2 fun y x d => ?_⟩
    · dsimp only
      split_ifs with h
      · rw [pnFn_runM] at h ⊢
        rcases pn_spec nf m y x with n | ⟨-, -, -, -, f, e⟩
        · exact (Bool.false_ne_true (h.2.symm.trans n)).elim
        · exact ⟨f, e.trans (le_mul_of_one_le_left (le_trans (by positivity) (F32.ulp_ge _))
            (one_le_zpow₀ (by norm_num) hp))⟩
      · exact c.sound.1 y x hy hx y0 x0
    · split_ifs with h
      · rw [pnFn_runM] at h
        rcases pn_spec nf m y x with n | ⟨a, b, a0, b0, -⟩
        · exact (Bool.false_ne_true (h.2.symm.trans n)).elim
        · exact (d ⟨a, b, a0, b0⟩).elim
      · rfl
  theorem_ := thm

namespace NoFma

def atan2f_p0 : TryMode := tryAtan2f F32.P0.NoFma.Row.atan2f_p0 (by decide) true
  "mathri_atan2f_p0_nofma_any" "Mathri.Atan2.Any.NoFma.atan2f_p0"
def atan2f_p12 : TryMode := tryAtan2f F32.P12.NoFma.Row.atan2f_p12 (by decide) true
  "mathri_atan2f_p12_nofma_any" "Mathri.Atan2.Any.NoFma.atan2f_p12"
def atan2f_p13 : TryMode := tryAtan2f F32.P13.NoFma.atan2f_p13 (by decide) true
  "mathri_atan2f_p13_nofma_any" "Mathri.Atan2.Any.NoFma.atan2f_p13"

end NoFma

end Mathri.Atan2.Any
