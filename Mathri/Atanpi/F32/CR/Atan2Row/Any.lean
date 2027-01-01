/-
`atan2pif` on the rows of `Mathri.Atan2.Row.cellFn`, in the directed rounding modes: NaN, or `atan2(y, x)/π` rounded
in the mode (`anyFn_spec`). Where its rounding test fails and outside its range it runs the program on the
arctangent core (`Mathri.Atan2.Any.crFn`), called as a cold function, which is NaN where it does not decide
either. Next to `±1/2` and `±1` the operands are moved (`Mathri.Atan2.Row.Moved`): no binary32 lies between
the two values.
-/
module

public import Mathri.Atan2.Row.Cell32
public import Mathri.Atanpi.F32.CR.Atan2Row.Rows
public import Mathri.Atan2.F32.AnyMode.CrFn
public import Mathri.Atanpi.Atan2Spec
public import Mathri.Promise.Try
import Mathri.Atanpi.F32.IN.Atan2Near
import Mathri.F32.DirGap

@[expose] public section

namespace Mathri.Atanpi.F32.CR.Atan2Row.Any

open Mathri.IR Mathri.Atanpi Mathri.Atan2.Row FloatLib.Floats
open Mathri.Real (atan2R)
open Mathri.Atanpi.F32.IN (near_half near_one sameSide_gap)

/-- The program of the caller's mode. -/
def anyFn (name : String) : Fn2 :=
  cellFn Data.K true (Mathri.Atan2.Any.crFn false true "mathri_atan2pif_cr_core") "atan2pif_any_slow" name

/-- **In every directed mode** NaN, or the rounding of `atan2(y, x)/π`. -/
theorem anyFn_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (y x : Binary32) :
    ExecFloat.Binary.isNaN ((anyFn name).runM m y x) = true ∨
      F32.Fin32 y ∧ F32.Fin32 x ∧ F32.val y ≠ 0 ∧ F32.val x ≠ 0 ∧
        F32.IsRound m (atan2piR (F32.val y) (F32.val x)) ((anyFn name).runM m y x) := by
  rcases cellFn_moved m tab (by decide +kernel) (by decide +kernel) (by decide +kernel) true
    (Mathri.Atan2.Any.crFn false true "mathri_atan2pif_cr_core") "atan2pif_any_slow" name y x with h |
      ⟨a, b, c, d, y', x', hv, e, -⟩
  · unfold anyFn
    rw [h, Mathri.Atan2.Any.crFn_runM]
    exact Mathri.Atan2.Any.cr_spec false true m y x
  · refine .inr ⟨a, b, c, d, ?_⟩
    rw [atan2piR, ← one_div_mul_eq_div]
    rcases hv with ⟨e1, e2⟩ | ⟨-, ⟨e1, k1, k2, k3, k4⟩ | ⟨e1, k1, k2, k3, k4, k5⟩⟩
    · rwa [e1, e2] at e
    · rw [e1] at e
      obtain ⟨C, n, hC, h1, hs⟩ := near_half c d k1 k2 k3 k4
      obtain ⟨g, s⟩ := sameSide_gap hC h1 hs
      exact F32.isRound_gap hm g s e
    · rw [e1] at e
      obtain ⟨C, n, hC, h1, hs⟩ := near_one c k2 k1 k3 k4 k5
      obtain ⟨g, s⟩ := sameSide_gap hC h1 hs
      exact F32.isRound_gap hm g s e

/-- `mathri_atan2pif_cr` outside round-to-nearest, with FMA. -/
def atan2pifDir : TryDir where
  k := .f32x2
  func := "atan2pif"
  F := .mk fun p : ℝ × ℝ => atan2piR p.1 p.2
  dom p := p.1 ≠ 0 ∧ p.2 ≠ 0
  alt := anyFn "mathri_atan2pif_cr_any"
  anyMode m hm d := by
    change ExecFloat.Binary.isNaN ((anyFn "mathri_atan2pif_cr_any").runM m d.1 d.2) = true ∨ _
    refine (anyFn_spec _ hm d.1 d.2).imp_right fun ⟨fy, fx, y0, x0, r⟩ => ⟨⟨fy, fx⟩, ⟨y0, x0⟩, ?_⟩
    change F32.IsRound m ((Erased.mk fun p : ℝ × ℝ => atan2piR p.1 p.2).out (F32.val d.1, F32.val d.2))
      ((anyFn "mathri_atan2pif_cr_any").runM m d.1 d.2)
    rw [Erased.out_mk]; exact r
  theorem_ := "Mathri.Atanpi.F32.CR.Atan2Row.Any.atan2pifDir"

end Mathri.Atanpi.F32.CR.Atan2Row.Any
