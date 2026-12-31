/-
The binary64 `atan2pi` without FMA outside round-to-nearest, in the caller's mode: the programs of the
FMA-free ladder first try `pointFn` (`Mathri.TryMode`), and `mathri_atan2pi_cr` first tries `a2nCRFn`
(`Mathri.TryDir`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.Atan2Inst
public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Point
public import Mathri.Atanpi.F64.P4.NoFma.Atan2Row
public import Mathri.Atanpi.F64.P6.NoFma.Atan2Row
import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Spec
import Mathri.F64.Special
import Mathri.Promise

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Inst

open Mathri.IR Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- The faithful try at p0 and the ratio shortcut from p4 on. -/
def pointFn (p : ℤ) : Fn2D := if p = 0 then a2nFn else a2rFn

theorem pointFn_spec {p : ℤ} (hp : p = 0 ∨ 4 ≤ p) {m : Mode} (hm : IvDir m) (y x : Binary64) :
    let r := (pointFn p).runM m y x
    ExecFloat.Binary.isNaN r = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 r ∧
        |val r - atan2piR (val y) (val x)| ≤ 2 ^ p * ulp (atan2piR (val y) (val x))) := by
  dsimp only [pointFn]
  rcases hp with rfl | hp
  · rw [ite_eq_left (rfl : (0 : ℤ) = 0), a2nFn_runM, zpow_zero, one_mul]
    exact a2nF_spec hm y x
  rw [ite_eq_right (by omega : p ≠ 0), a2rFn_runM]
  rcases a2rF_spec hm y x with h | ⟨fy, fx, y0, x0, e⟩
  · exact .inl h
  exact .inr ⟨fy, fx, y0, x0, F64.close_mono e hp⟩

/-- A program of `atan2pi` within `2^p` ulp, after trying `pointFn` outside
round-to-nearest. -/
theorem try_spec {f : Fn2D} {p : ℤ} (hp : p = 0 ∨ 4 ≤ p) (hf : Atan2piSpec64 f.run p) (m : Mode)
    (hm : m.InC) : Atan2piSpec64 (fun y x => Kind.runTry .f64x2 f (pointFn p) m (y, x)) p := by
  have key : ∀ y x, Kind.runTry .f64x2 f (pointFn p) m (y, x) = f.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (Kind.runTry .f64x2 f (pointFn p) m (y, x)) ∧
        |val (Kind.runTry .f64x2 f (pointFn p) m (y, x)) - atan2piR (val y) (val x)| ≤
          2 ^ p * ulp (atan2piR (val y) (val x))) := by
    intro y x
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN ((pointFn p).runM m y x) = false
      then (pointFn p).runM m y x else f.run y x) = f.run y x ∨ (_ ∧ _ ∧ _ ∧ _ ∧
        Fin64 (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN ((pointFn p).runM m y x) = false
          then (pointFn p).runM m y x else f.run y x) ∧
        |val (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN ((pointFn p).runM m y x) = false
          then (pointFn p).runM m y x else f.run y x) - _| ≤ _)
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hnan⟩ := h
    rcases pointFn_spec hp (hm.resolve_left hn) y x with c | c
    · rw [c] at hnan; cases hnan
    · exact .inr c
  obtain ⟨h1, e1, e2, e3, e4, e5⟩ := hf
  have special : ∀ y x, ¬ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0) →
      Kind.runTry .f64x2 f (pointFn p) m (y, x) = f.run y x :=
    fun y x h => (key y x).resolve_right fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩
  have nf : ∀ z : Binary64, ExecFloat.Binary.isFinite z = false → ¬ Fin64 z := fun z hz h => by
    unfold Fin64 at h
    rw [hz] at h
    cases h
  refine ⟨fun y x hy hx y0 x0 => ?_, fun y x h => ?_, fun y x hy y0 hx => ?_,
    fun y x hy y0 hx x0 => ?_, fun y x hy y0 hx => ?_, fun y x hy hx => ?_⟩
  · rcases key y x with h | ⟨-, -, -, -, fr, er⟩
    · simp only [h]; exact h1 y x hy hx y0 x0
    · exact ⟨fr, er⟩
  · simp only
    rw [special y x (fun c => h.elim (fun n => sp64_nan_not_fin n c.1)
      (fun n => sp64_nan_not_fin n c.2.1))]
    exact e1 y x h
  · simp only
    rw [special y x (fun c => c.2.2.1 y0)]
    exact e2 y x hy y0 hx
  · simp only
    rw [special y x (fun c => c.2.2.2 x0)]
    exact e3 y x hy y0 hx x0
  · simp only
    rw [special y x (fun c => nf x hx.1 c.2.1)]
    exact e4 y x hy y0 hx
  · simp only
    rw [special y x (fun c => nf y hy.1 c.1)]
    exact e5 y x hy hx

/-- `c` after `pointFn` outside round-to-nearest. -/
def alt (c : CertifiedAtan2pi) (hp : c.p = 0 ∨ 4 ≤ c.p) (thm : String) : TryMode :=
  ⟨atan2pi, fun g _ => fun
      | .cr => Atan2piSpec64CR (fun y x => g (y, x))
      | .p n => Atan2piSpec64 (fun y x => g (y, x)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAtan2pi c, pointFn c.p,
    fun m hm => try_spec hp c.sound m hm, thm⟩

def p0 : TryMode := alt F64.P0.Atan2Row.p0NoFma (by decide) "Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Inst.p0"
def p4 : TryMode :=
  alt F64.P4.NoFma.Atan2Row.atan2pi_p4 (by decide) "Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Inst.p4"
def p6 : TryMode :=
  alt F64.P6.NoFma.Atan2Row.atan2pi_p6 (by decide) "Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Inst.p6"

/-- `mathri_atan2pi_cr` without FMA in the directed modes. -/
def altDir : TryDir where
  k := .f64x2
  func := "atan2pi"
  F := .mk fun d => atan2piR d.1 d.2
  dom := fun _ => True
  alt := a2nCRFn
  anyMode := fun m hm d => by
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (a2nCRFn.runM m d.1 d.2) = true ∨
      (Fin64 d.1 ∧ Fin64 d.2) ∧ True ∧
        IsRound m (atan2piR (val d.1) (val d.2)) (a2nCRFn.runM m d.1 d.2)
    rw [a2nCRFn_runM]
    rcases a2nCR_spec hm d.1 d.2 with c | ⟨a, b, c⟩
    · exact .inl c
    · exact .inr ⟨⟨a, b⟩, trivial, c⟩
  theorem_ := "Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Inst.altDir"

end Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Inst
