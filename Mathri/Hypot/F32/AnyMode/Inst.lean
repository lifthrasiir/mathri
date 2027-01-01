/-
`mathri_hypotf_p1` and `_p20` outside round-to-nearest, in the caller's mode: they first try `anFn`
(`Mathri.TryMode`). `mathri_hypotf_cr` takes its directed modes from `anCRFn`, the same program
(`Mathri.TryDir`).
-/
module

public import Mathri.Hypot.F32.AnyMode.Fn
public import Mathri.Hypot.Promise
public import Mathri.Hypot.F32.P1.Gen
public import Mathri.Hypot.F32.P20.Gen
public import Mathri.Hypot.F32.P20.GenD
import Mathri.F32.Special

@[expose] public section

namespace Mathri.Hypot.F32.AnyMode.Inst

open Mathri.IR Mathri.Hypot Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A program of `hypotf` within `2^p` ulp, `p ≥ 0`, after trying `anFn` outside round-to-nearest.
-/
theorem try_spec {f : Fn2} {p : ℤ} (hp : 0 ≤ p) (hf : HypotSpec32 f.run p) (m : IR.Mode) :
    HypotSpec32 (fun x y => Kind.runTry .f32x2 f anFn m (x, y)) p := by
  have key : ∀ x y, Kind.runTry .f32x2 f anFn m (x, y) = f.run x y ∨
      (Fin32 x ∧ Fin32 y ∧ 0 < norm (val x) (val y) ∧ Fin32 (Kind.runTry .f32x2 f anFn m (x, y)) ∧
        |val (Kind.runTry .f32x2 f anFn m (x, y)) - norm (val x) (val y)| ≤
          ulp (norm (val x) (val y))) := by
    intro x y
    change (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anFn.runM m x y) = false
      then anFn.runM m x y else f.run x y) = f.run x y ∨ (_ ∧ _ ∧ _ ∧
        Fin32 (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anFn.runM m x y) = false
          then anFn.runM m x y else f.run x y) ∧
        |val (if m ≠ .nearest ∧ ExecFloat.Binary.isNaN (anFn.runM m x y) = false
          then anFn.runM m x y else f.run x y) - _| ≤ _)
    split_ifs with h
    swap
    · exact .inl rfl
    obtain ⟨-, hnan⟩ := h
    rw [anFn_runM] at hnan ⊢
    rcases anF_spec m x y with c | c | c
    · rw [c] at hnan; cases hnan
    · exact .inl (c.2.2.2.2.trans (hf.2.2.2 x y c.1 c.2.1 c.2.2.1 c.2.2.2.1).symm)
    · exact .inr c
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have special : ∀ x y, ¬ (Fin32 x ∧ Fin32 y) → Kind.runTry .f32x2 f anFn m (x, y) = f.run x y :=
    fun x y h => (key x y).resolve_right fun c => h ⟨c.1, c.2.1⟩
  have inf_nf : ∀ x, IsInf32 x → ¬ Fin32 x := by
    rintro x (rfl | rfl) <;> unfold Fin32 <;> decide +kernel
  refine ⟨fun x y hx hy => ?_, fun x y hxy => ?_, fun x y hn hni => ?_, fun x y hx hy x0 y0 => ?_⟩
  · rcases key x y with h | ⟨-, -, -, fr, er⟩
    · simp only [h]; exact h1 x y hx hy
    · refine .inl ⟨fr, er.trans (le_mul_of_one_le_left ?_ (one_le_zpow₀ (by norm_num) hp))⟩
      exact (abs_nonneg _).trans er
  · simp only
    rw [special x y (fun c => hxy.elim (fun i => inf_nf x i c.1) (fun i => inf_nf y i c.2))]
    exact h2 x y hxy
  · have nf : ∀ z : Binary32, ExecFloat.Binary.isNaN z = true → ¬ Fin32 z := fun z hz hf => by
      have e := Model.isNaN_eq_false_of_isFinite_eq_true (ExecFloat.Binary.toModel z) hf
      change (ExecFloat.Binary.toModel z).isNaN = true at hz
      rw [hz] at e
      cases e
    simp only
    rw [special x y (fun c => hn.elim (fun n => nf x n c.1) (fun n => nf y n c.2))]
    exact h3 x y hn hni
  · rcases key x y with h | ⟨-, -, N0, -⟩
    · simp only [h]; exact h4 x y hx hy x0 y0
    · rw [x0, y0] at N0
      simp [norm] at N0

/-- `c` after `anFn` outside round-to-nearest. -/
def alt (c : CertifiedHypotf) (hp : 0 ≤ c.p) (thm : String) : TryMode :=
  ⟨hypotf, fun g _ => fun
      | .cr => HypotSpec32CR (fun x y => g (x, y))
      | .p n => HypotSpec32 (fun x y => g (x, y)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofHypotf c, anFn,
    fun m _ => try_spec hp c.sound m, thm⟩

def p1 : TryMode := alt P1.Gen.certified (by decide) "Mathri.Hypot.F32.AnyMode.Inst.p1"
def p20 : TryMode := alt P20.Gen.certified (by decide) "Mathri.Hypot.F32.AnyMode.Inst.p20"
/-- For the FMA-free ladder of x86, which runs `_p20_d` in its SPMD versions. -/
def p20D : TryMode := alt P20.GenD.certified (by decide) "Mathri.Hypot.F32.AnyMode.Inst.p20D"

def altDir : TryDir where
  k := .f32x2
  func := "hypotf"
  F := .mk fun d => norm d.1 d.2
  dom := fun _ => True
  alt := anCRFn
  anyMode := fun m hm d => by
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (anFn.runM m d.1 d.2) = true ∨
      (Fin32 d.1 ∧ Fin32 d.2) ∧ True ∧
        F32.IsRound m (norm (val d.1) (val d.2)) (anFn.runM m d.1 d.2)
    rw [anFn_runM]
    rcases anF_cr hm d.1 d.2 with c | ⟨a, c⟩
    · exact .inl c
    · exact .inr ⟨a, trivial, c⟩
  theorem_ := "Mathri.Hypot.F32.AnyMode.Inst.altDir"

end Mathri.Hypot.F32.AnyMode.Inst
