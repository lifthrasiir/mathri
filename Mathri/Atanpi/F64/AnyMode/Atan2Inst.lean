/-
The binary64 `atan2pi` outside round-to-nearest, in the caller's mode: every `mathri_atan2pi_pN`
with FMA first tries a program with one division on the rows of `atan2pif_cr` (`Mathri.TryMode`),
the faithful `a2pFn` for `_p0` and the looser `a2pLooseFn` for the others, and `mathri_atan2pi_cr`
first tries `a2CRFn` (`Mathri.TryDir`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.Atan2Fn
public import Mathri.Atanpi.F64.AnyMode.Atan2RowFn
public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F64.P0.Atan2Row
public import Mathri.Atanpi.F64.P4.Atan2Row
public import Mathri.Atanpi.F64.P6.Atan2Row
public import Mathri.Atanpi.F64.P13.Atan2Gen
public import Mathri.Promise.Try
import Mathri.Atanpi.F64.AnyMode.Atan2RowMain
import Mathri.Atanpi.F64.AnyMode.Atan2Spec
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.Atan2Inst

open Mathri.IR Mathri.Atanpi Mathri.F64 FloatLib.Floats

/-- What the program tried first promises: NaN, or a result within `c` ulp at finite nonzero
arguments. -/
def Tries (g : Fn2D) (c : ℝ) : Prop :=
  ∀ m : Mode, (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ y x, ExecFloat.Binary.isNaN (g.runM m y x) = true ∨
    (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (g.runM m y x) ∧
      |val (g.runM m y x) - atan2piR (val y) (val x)| ≤ c * ulp (atan2piR (val y) (val x)))

/-- A program of `atan2pi` within `2^p` ulp after trying `g`, within `c ≤ 2^p` ulp, outside
round-to-nearest. -/
theorem try_spec {f g : Fn2D} {p : ℤ} {c : ℝ} (hg : Tries g c) (hp : c ≤ 2 ^ p)
    (hf : Atan2piSpec64 f.run p) (m : Mode) (hm : m.InC) : Atan2piSpec64 (fun y x => Kind.runTry .f64x2 f g m (y, x)) p := by
  have key : ∀ y x, Kind.runTry .f64x2 f g m (y, x) = f.run y x ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (Kind.runTry .f64x2 f g m (y, x)) ∧
        |val (Kind.runTry .f64x2 f g m (y, x)) - atan2piR (val y) (val x)| ≤
          c * ulp (atan2piR (val y) (val x))) := by
    intro y x
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (g.runM m y x) = false
      then g.runM m y x else f.run y x) = f.run y x ∨ (_ ∧ _ ∧ _ ∧ _ ∧
        Fin64 (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (g.runM m y x) = false
          then g.runM m y x else f.run y x) ∧
        |val (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (g.runM m y x) = false
          then g.runM m y x else f.run y x) - _| ≤ _)
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨hn, hnan⟩ := h
    rcases hg m (hm.resolve_left hn) y x with c | c
    · rw [c] at hnan; cases hnan
    · exact .inr c
  obtain ⟨h1, e1, e2, e3, e4, e5⟩ := hf
  have special : ∀ y x, ¬ (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0) →
      Kind.runTry .f64x2 f g m (y, x) = f.run y x :=
    fun y x h => (key y x).resolve_right fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩
  have nf : ∀ z : Binary64, ExecFloat.Binary.isFinite z = false → ¬ Fin64 z := fun z hz h => by
    unfold Fin64 at h
    rw [hz] at h
    cases h
  refine ⟨fun y x hy hx y0 x0 => ?_, fun y x h => ?_, fun y x hy y0 hx => ?_,
    fun y x hy y0 hx x0 => ?_, fun y x hy y0 hx => ?_, fun y x hy hx => ?_⟩
  · rcases key y x with h | ⟨-, -, -, -, fr, er⟩
    · simp only [h]; exact h1 y x hy hx y0 x0
    · exact ⟨fr, er.trans (mul_le_mul_of_nonneg_right hp (le_trans (by positivity) (ulp_ge _)))⟩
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

/-- `c` after `g` outside round-to-nearest. -/
def alt (c : CertifiedAtan2pi) {g : Fn2D} {b : ℝ} (hg : Tries g b) (hp : b ≤ 2 ^ c.p) (thm : String) : TryMode :=
  ⟨atan2pi, fun r _ => fun
      | .cr => Atan2piSpec64CR (fun y x => r (y, x))
      | .p n => Atan2piSpec64 (fun y x => r (y, x)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofAtan2pi c, g,
    fun m hm => try_spec hg hp c.sound m hm, thm⟩

theorem tries_row : Tries a2pFn 1 := fun _ hm y x => a2pFn_spec hm y x

theorem tries_loose : Tries a2pLooseFn 16 := fun _ hm y x => a2pLooseFn_spec hm y x

def p0 : TryMode := alt F64.P0.Atan2Row.p0 tries_row (by norm_num [F64.P0.Atan2Row.p0]) "Mathri.Atanpi.F64.AnyMode.Atan2Inst.p0"
def p4 : TryMode :=
  alt F64.P4.Atan2Row.atan2pi_p4 tries_loose (by norm_num [F64.P4.Atan2Row.atan2pi_p4]) "Mathri.Atanpi.F64.AnyMode.Atan2Inst.p4"
def p6 : TryMode :=
  alt F64.P6.Atan2Row.atan2pi_p6 tries_loose (by norm_num [F64.P6.Atan2Row.atan2pi_p6]) "Mathri.Atanpi.F64.AnyMode.Atan2Inst.p6"
def p13 : TryMode :=
  alt F64.P13.Atan2Gen.p13 tries_loose (by norm_num [F64.P13.Atan2Gen.p13]) "Mathri.Atanpi.F64.AnyMode.Atan2Inst.p13"

/-- `mathri_atan2pi_cr` in the directed modes. -/
def altDir : TryDir where
  k := .f64x2
  func := "atan2pi"
  F := .mk fun d => atan2piR d.1 d.2
  dom := fun _ => True
  alt := a2CRFn
  anyMode := fun m hm d => by
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (a2CRFn.runM m d.1 d.2) = true ∨
      (Fin64 d.1 ∧ Fin64 d.2) ∧ True ∧
        IsRound m (atan2piR (val d.1) (val d.2)) (a2CRFn.runM m d.1 d.2)
    rw [a2CRFn_runM]
    rcases a2CR_spec hm d.1 d.2 with c | ⟨a, b, c⟩
    · exact .inl c
    · exact .inr ⟨⟨a, b⟩, trivial, c⟩
  theorem_ := "Mathri.Atanpi.F64.AnyMode.Atan2Inst.altDir"

end Mathri.Atanpi.F64.AnyMode.Atan2Inst
