/-
What `exp10f_in` runs outside the range of its fast path: the ends of a tiny `x` and a huge one by selects
(`Mathri.Exp2.expOuter32_or`), else the earlier program; and that program with these in the place of its branches
outside the kernel's range (`e10fMidFn`).
-/
module

public import Mathri.Exp10.F32.IN.Fn
public import Mathri.Exp10.Spec
public import Mathri.Exp2.F32.IN.Outer
import Mathri.Exp10.Real
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F32 Mathri.Exp2 Mathri.CellPoly FloatLib.Floats

/-- The words of `2^-26` and `45.5`. -/
def wOut10 : ℕ := 0x32800000
def wOutB10 : ℕ := 0x42360000

/-- `exp10f_in` outside the fast path. -/
def exp10OuterFn (mid : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  outerFn expOuter32 wOut10 wOutB10 mid slow slowName name

/-- **`exp10OuterFn` encloses strictly in each mode** in which the slow path does. -/
theorem exp10OuterFn_spec (mid : Bool) {slow : Fn1I} {m : IR.Mode} (hS : Exp10Spec32In (slow.runM m)) (slowName name : String) : Exp10Spec32In ((exp10OuterFn mid slow slowName name).runM m) := by
  have h1 : Real.log 10 ≤ 2303 / 1000 := by
    refine ln10_mem.2.trans ?_
    unfold ln10Hi; push_cast; norm_num
  have h2 : 23 / 10 ≤ Real.log 10 := by
    refine le_trans ?_ ln10_mem.1
    unfold ln10Lo; push_cast; norm_num
  have key := expOuter32_or (S := wOut10) (B := wOutB10) (by decide) (by decide) (by decide) log10_pos
    (by rw [show wordAbs32 wOut10 = 1 / 2 ^ 26 by unfold wordAbs32 wOut10; norm_num]; linarith only [h1])
    (by rw [show wordAbs32 wOutB10 = 91 / 2 by unfold wordAbs32 wOutB10; norm_num]; linarith only [h2])
    mid slow slowName name m
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow (x : Binary32) (h : ¬ Fin32 x) := (key x).resolve_right fun h' => h h'.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hslow _ (by decide)).trans hinf, (hslow _ (by decide)).trans hninf⟩
  · refine (key x).elim (fun e => (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (hin x hx)) fun h => ?_
    have := h.2.2
    rwa [mul_comm, ← Real.rpow_def_of_pos (by norm_num)] at this
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hslow x (nan_not_fin hx))).mpr (hnan x hx)

/-- The program: the kernel's range of `e10fInFn` in front, `rest` on the other inputs. -/
def e10fMidFn (ker : Exp [.u32, .f32] .f64) (Ein : List (Nat × Nat)) (H : ExHash) (rest : Fn1I)
    (restName name : String) : Fn1I :=
  ⟨name, .note (.rem "Interval version: returns [lo, hi] around 10^x, rounded in the caller's mode.") <|
  .note (.rem "One unsigned test selects 2^-27 <= |x| below overflow: the exceptions or kernel.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 e10FastLoW)))
      (.word (BitVec.ofNat 32 e10FastSpanW)))
    (cpTailXIR H Ein ker)
    (.call (ps := [.f32]) (params := ["x"]) restName .hot rest.body (.tcons (v# 1) .tnil)))⟩

/-- `e10fMidFn` returns what `e10fInFn` does, or `rest`. -/
theorem e10fMidFn_or (ker : Exp [.u32, .f32] .f64) (Ein : List (Nat × Nat)) (H : ExHash) (rest : Fn1I)
    (restName name name' : String) (m : IR.Mode) (x : Binary32) :
    (Fin32 x ∧ (e10fMidFn ker Ein H rest restName name).runM m x = (e10fInFn ker Ein H name').runM m x) ∨
      (e10fMidFn ker Ein H rest restName name).runM m x = rest.runM m x := by
  unfold e10fMidFn e10fInFn e10fInIR Fn1I.runM
  simp only [Exp.evalM, Env.get]
  split_ifs with h
  · refine .inl ⟨?_, rfl⟩
    have h' := of_decide_eq_true h
    rw [BitVec.toNat_sub, word_abs_toNat _ (bits32_lt x)] at h'
    have e1 : (BitVec.ofNat 32 e10FastLoW).toNat = 0x32000000 := by decide
    have e2 : (BitVec.ofNat 32 e10FastSpanW).toNat = 0x101a209b := by decide
    rw [e1, e2] at h'
    exact fin_of_magword (by omega)
  all_goals exact .inr rfl

/-- **`e10fMidFn` encloses strictly in every mode**, if `e10fInFn` and `rest` do. -/
theorem e10fMidFn_spec {ker : Exp [.u32, .f32] .f64} {Ein : List (Nat × Nat)} {H : ExHash} {rest : Fn1I}
    {name' : String} (h1 : ∀ m, Exp10Spec32In ((e10fInFn ker Ein H name').runM m))
    (h2 : ∀ m, Exp10Spec32In (rest.runM m)) (restName name : String) (m : IR.Mode) :
    Exp10Spec32In ((e10fMidFn ker Ein H rest restName name).runM m) := by
  have key := e10fMidFn_or ker Ein H rest restName name name' m
  obtain ⟨hin, hnan, hinf, hninf⟩ := h2 m
  have hr (x : Binary32) (h : ¬ Fin32 x) := (key x).resolve_left fun h' => h h'.1
  refine ⟨fun x hx => ?_, fun x hx => ?_, (hr _ (by decide)).trans hinf, (hr _ (by decide)).trans hninf⟩
  · rcases key x with ⟨-, e⟩ | e
    · exact (congrArg (fun r => EnclX r.1 r.2 _) e).mpr ((h1 m).1 x hx)
    · exact (congrArg (fun r => EnclX r.1 r.2 _) e).mpr (hin x hx)
  · exact (congrArg (fun r => ExecFloat.Binary.isNaN r.1 = true ∧ ExecFloat.Binary.isNaN r.2 = true)
      (hr x (nan_not_fin hx))).mpr (hnan x hx)

end Mathri.Exp10
