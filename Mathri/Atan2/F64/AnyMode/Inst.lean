/-
The binary64 `atan2` outside round-to-nearest, in the caller's mode: every `mathri_atan2_pN` with
FMA first tries `arFn` (`Mathri.TryMode`), and `mathri_atan2_cr` first tries `zmCRFn`
(`Mathri.TryDirSplit`), its SPMD versions `aoCRFn`.
-/
module

public import Mathri.Atan2.F64.AnyMode.Fn
public import Mathri.Atan2.F64.AnyMode.RowFn
public import Mathri.Atan2.F64.AnyMode.ZFn
public import Mathri.Atan2.Promise
public import Mathri.Atan2.F64.P0.Row
public import Mathri.Atan2.F64.P3.Row
public import Mathri.Atan2.F64.P6.Row
public import Mathri.Atan2.F64.P12.Inst
public import Mathri.Atan2.F64.P27.Inst
public import Mathri.Promise.Try
public import Mathri.Promise.TryDirSplit
import Mathri.Atan2.F64.AnyMode.RowSpec
import Mathri.Atan2.F64.AnyMode.Spec
import Mathri.Atan2.F64.AnyMode.ZSpec
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode.Inst

open Mathri.IR Mathri.Atan2 Mathri.F64 FloatLib.Floats
open Mathri.Real (atan2R)

/-- A program of `atan2` within `2^p` ulp, `p ≥ 0`, after trying `arFn` outside
round-to-nearest. -/
theorem try_spec {f : Fn2D} {p : ℤ} (hp : 0 ≤ p) (hf : Atan2Spec64 f.run p) (m : Mode)
    (hm : m.InC) : Atan2Spec64 (fun y x => Kind.runTry .f64x2 f arFn m (y, x)) p := by
  have key : ∀ y x, Kind.runTry .f64x2 f arFn m (y, x) = f.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (Kind.runTry .f64x2 f arFn m (y, x)) ∧
        |val (Kind.runTry .f64x2 f arFn m (y, x)) - atan2R (val y) (val x)| ≤
          ulp (atan2R (val y) (val x))) := by
    intro y x
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (arFn.runM m y x) = false
      then arFn.runM m y x else f.run y x) = f.run y x ∨ (_ ∧ _ ∧ _ ∧ _ ∧
        Fin64 (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (arFn.runM m y x) = false
          then arFn.runM m y x else f.run y x) ∧
        |val (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (arFn.runM m y x) = false
          then arFn.runM m y x else f.run y x) - _| ≤ _)
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hnan⟩ := h
    rcases arFn_spec (hm.resolve_left hn) y x with c | c
    · rw [c] at hnan; cases hnan
    · exact .inr c
  obtain ⟨h1, e1, e2, e3, e4, e5⟩ := hf
  have special : ∀ y x, ¬ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0) →
      Kind.runTry .f64x2 f arFn m (y, x) = f.run y x :=
    fun y x h => (key y x).resolve_right fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩
  have nf : ∀ z : Binary64, ExecFloat.Binary.isFinite z = false → ¬ Fin64 z := fun z hz h => by
    unfold Fin64 at h
    rw [hz] at h
    cases h
  refine ⟨fun y x hy hx y0 x0 => ?_, fun y x h => ?_, fun y x hy y0 hx => ?_,
    fun y x hy y0 hx x0 => ?_, fun y x hy y0 hx => ?_, fun y x hy hx => ?_⟩
  · rcases key y x with h | ⟨-, -, -, -, fr, er⟩
    · simp only [h]; exact h1 y x hy hx y0 x0
    · refine ⟨fr, er.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans er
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

/-- `c` after `arFn` outside round-to-nearest. -/
def alt (c : CertifiedAtan2) (hp : 0 ≤ c.p) (thm : String) : TryMode :=
  ⟨atan2, fun g _ => fun
      | .cr => Atan2Spec64CR (fun y x => g (y, x))
      | .p n => Atan2Spec64 (fun y x => g (y, x)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAtan2 c, arFn,
    fun m hm => try_spec hp c.sound m hm, thm⟩

def p0 : TryMode := alt P0.Row.atan2_p0 (by decide) "Mathri.Atan2.F64.AnyMode.Inst.p0"
def p3 : TryMode := alt P3.Row.atan2_p3 (by decide) "Mathri.Atan2.F64.AnyMode.Inst.p3"
def p6 : TryMode := alt P6.Row.atan2_p6 (by decide) "Mathri.Atan2.F64.AnyMode.Inst.p6"
def p12 : TryMode := alt P12.Inst.atan2_p12 (by decide) "Mathri.Atan2.F64.AnyMode.Inst.p12"
def p27 : TryMode := alt P27.Inst.atan2_p27 (by decide) "Mathri.Atan2.F64.AnyMode.Inst.p27"

/-- The scalar `mathri_atan2_cr` in the directed modes. -/
def dir : TryDir where
  k := .f64x2
  func := "atan2"
  F := .mk fun d => atan2R d.1 d.2
  dom := fun _ => True
  alt := zmCRFn
  anyMode := fun m hm d => by
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (zmCRFn.runM m d.1 d.2) = true ∨
      (Fin64 d.1 ∧ Fin64 d.2) ∧ True ∧
        IsRound m (atan2R (val d.1) (val d.2)) (zmCRFn.runM m d.1 d.2)
    rcases zmCR_spec hm d.1 d.2 with c | ⟨a, b, c⟩
    · exact .inl c
    · exact .inr ⟨⟨a, b⟩, trivial, c⟩
  theorem_ := "Mathri.Atan2.F64.AnyMode.Inst.altDir"

/-- `mathri_atan2_cr` in the directed modes: on lanes `aoCRFn`, as `zmCRFn` runs both of its sides for mixed lanes. -/
def altDir : TryDirSplit where
  scalar := dir
  spmd := aoCRFn
  anyMode := fun m _ d => by
    unfold dir
    dsimp only
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (aoCRFn.runM m d.1 d.2) = true ∨
      (Fin64 d.1 ∧ Fin64 d.2) ∧ True ∧
        IsRound m (atan2R (val d.1) (val d.2)) (aoCRFn.runM m d.1 d.2)
    rw [aoCRFn_runM]
    rcases aoCR_spec m d.1 d.2 with c | ⟨a, b, c⟩
    · exact .inl c
    · exact .inr ⟨⟨a, b⟩, trivial, c⟩

end Mathri.Atan2.F64.AnyMode.Inst
