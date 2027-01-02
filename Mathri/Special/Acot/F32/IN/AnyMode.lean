/-
`mathri_acotf_in` in the caller's rounding mode, for `Mathri.TryIn`: as the program of round-to-nearest,
`atan2f_in` at `(±1, |x|)`, on the programs of `mathri_atan2f_in` in the caller's mode: the rows of
`mathri_atan2f_cr` with FMA (`Mathri.Atan2.Row.inAnyFn`), the reduction of
`Mathri.Atan2.F32.AnyMode.InFn` without. Their ends are right in every mode, or NaN: at `x = ±0`, the
infinities and NaN always, and there the program of round-to-nearest takes the argument.
-/
module

public import Mathri.Special.Acot.Promise
public import Mathri.Special.Acot.F32.Fn
public import Mathri.Promise.TryIn
public import Mathri.Atan2.F32.IN.RowAny
public import Mathri.Atan2.F32.AnyMode.In
import Mathri.Atan2.F32.CR.Row.Spec
import Mathri.F32.Class
import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Special.Acot.F32.IN.AnyMode

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The program on the kernel `T` of `atan2f_in`, called `callee`. -/
def anyFn (T : Fn2I) (callee : String) : Fn1I :=
  ⟨"mathri_acotf_in", .call (ps := [.f32, .f32]) callee .dontCare T.body acotfArgs⟩

theorem anyFn_runM (T : Fn2I) (callee : String) (m : IR.Mode) (x : Binary32) :
    (anyFn T callee).runM m x = T.runM m (one32 x) (ExecFloat.Binary.abs x) := by
  simp only [Fn1I.runM, anyFn, Fn2I.runM, acotfArgs, Exp.evalM, Env.get, Env.pushT]
  rfl

/-- What the ends of a program for `atan2f_in` are where they are not NaN. -/
def Kernel (T : Fn2I) : Prop :=
  ∀ (m : IR.Mode) (y x : Binary32), ExecFloat.Binary.isNaN (T.runM m y x).1 = true ∨
    Fin32 y ∧ Fin32 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧
      EnclX (T.runM m y x).1 (T.runM m y x).2 (Mathri.Real.atan2R (val y) (val x))

private theorem spec {T : Fn2I} (hT : Kernel T) (callee : String) (m : IR.Mode) (x : Binary32) :
    ExecFloat.Binary.isNaN ((anyFn T callee).runM m x).1 = true ∨
      Fin32 x ∧ val x ≠ 0 ∧
        EnclX ((anyFn T callee).runM m x).1 ((anyFn T callee).runM m x).2 (acotR (val x)) := by
  rw [anyFn_runM]
  rcases hT m (one32 x) (ExecFloat.Binary.abs x) with n | ⟨-, fa, -, a0, e⟩
  · exact Or.inl n
  have fx : Fin32 x := by
    rw [Fin32, fin_iff_word] at fa ⊢
    rw [toNatBits_abs32] at fa
    have := bits32_lt x
    omega
  obtain ⟨-, -, -, a4, a5⟩ := args_spec fx
  have x0 : val x ≠ 0 := fun h => a0 (by rw [a4, h, abs_zero])
  rw [a4, a5 x0] at e
  exact Or.inr ⟨fx, x0, e⟩

/-- The `TryIn` on the kernel `T`. -/
def tryOf (T : Fn2I) (hT : Kernel T) (callee thm : String) : TryIn where
  F := acotfIn
  onRun := AcotSpec32In
  promise_iff f := by
    have e : f.runM .nearest = f.run := Fn1I.runM_nearest f
    change AcotSpec32In f.run ↔ AcotSpec32In (f.runM .nearest)
    rw [e]
  fn := anyFn T callee
  anyMode m f hf := by
    change AcotSpec32In (fun x =>
      if ExecFloat.Binary.isNaN ((anyFn T callee).runM m x).1 then f x else (anyFn T callee).runM m x)
    have key : ∀ x : Binary32, ¬(Fin32 x ∧ val x ≠ 0) →
        (if ExecFloat.Binary.isNaN ((anyFn T callee).runM m x).1 then f x
          else (anyFn T callee).runM m x) = f x := by
      intro x c
      rcases spec hT callee m x with n | s
      · exact ite_eq_left n
      · exact (c ⟨s.1, s.2.1⟩).elim
    have zero : ∀ w : Binary32, Fin32 w → val w = 0 → ¬(Fin32 w ∧ val w ≠ 0) := fun _ _ h c => c.2 h
    have nofin : ∀ w : Binary32, ExecFloat.Binary.isFinite w = false → ¬(Fin32 w ∧ val w ≠ 0) :=
      fun _ h c => Bool.false_ne_true (h.symm.trans c.1)
    have nan : ∀ w : Binary32, ExecFloat.Binary.isNaN w = true → ¬(Fin32 w ∧ val w ≠ 0) :=
      fun _ h c => Bool.false_ne_true ((Mathri.F32.not_nan_of_fin c.1).symm.trans h)
    have z0 : Fin32 zero32 ∧ val zero32 = 0 := zero_of_magword (by decide +kernel)
    have z1 : Fin32 (ExecFloat.Binary.ofNatBits 0x80000000) ∧
        val (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32) = 0 := zero_of_magword (by decide +kernel)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
    refine ⟨fun x fx x0 => ?_, ?_, ?_, ?_, ?_, fun x n => ?_⟩
    · dsimp only
      split_ifs with n
      · exact h1 x fx x0
      · exact ((spec hT callee m x).resolve_left n).2.2
    · exact (key _ (zero _ z0.1 z0.2)).trans h2
    · exact (key _ (zero _ z1.1 z1.2)).trans h3
    · exact (key _ (nofin _ (by decide +kernel))).trans h4
    · exact (key _ (nofin _ (by decide +kernel))).trans h5
    · dsimp only
      rw [key x (nan x n)]
      exact h6 x n
  theorem_ := thm

theorem rowKernel : Kernel (Mathri.Atan2.Row.inAnyFn Mathri.Atan2.F32.CR.Row.Data.K false
    "mathri_atan2f_in") := by
  intro m y x
  refine (Mathri.Atan2.Row.inAnyFn_moved m Mathri.Atan2.F32.CR.Row.tab (by decide +kernel) (by decide +kernel)
    (by decide +kernel) false "mathri_atan2f_in" y x).imp_right ?_
  rintro ⟨a, b, c, d, y', x', ⟨e1, e2⟩ | ⟨e, -⟩, r⟩
  · rw [e1, e2, one_mul] at r; exact ⟨a, b, c, d, r⟩
  · exact Bool.noConfusion e

theorem anyKernel : Kernel (Mathri.Atan2.Any.inFn true false "mathri_atan2f_in") := by
  intro m y x
  rw [Mathri.Atan2.Any.inFn_runM]
  exact Mathri.Atan2.Any.in_spec true false m y x

/-- The `TryIn` of `mathri_acotf_in` with FMA. -/
def acotfTryInFma : TryIn :=
  tryOf _ rowKernel "atan2f_in_any_fma_nf" "Mathri.Special.Acot.F32.IN.AnyMode.acotfTryInFma"

/-- The `TryIn` of `mathri_acotf_in` without FMA. -/
def acotfTryIn : TryIn :=
  tryOf _ anyKernel "atan2f_in_any_nf" "Mathri.Special.Acot.F32.IN.AnyMode.acotfTryIn"

end Mathri.Special.Acot.F32.IN.AnyMode
