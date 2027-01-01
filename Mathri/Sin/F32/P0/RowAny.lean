/-
`sinf` and `cosf` in every rounding mode with FMA, faithful with no axiom (docs/sinf.md): for `2^-12 ≤ |x| < 2^20` the row
kernel in the caller's mode (`Mathri.Sin.Row.kerD`), whose value `snapd` and the conversion round faithfully
(`Mathri.F64.snap_faithful`); any other `x` runs another such program `g`.
-/
module

public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.Sin.Promise
public import Mathri.Cos.Promise
import Mathri.F64.Snap
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.IR.Prim Mathri.F64 FloatLib.Floats

/-- The program over `g`, `c` the cosine. -/
def anyRowIR (c : Bool) (g : Fn1) (far : String) : Exp [.f32] .f32 :=
  .note (.rem "2^-12 <= |x| < 2^20, in the caller's mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x10000000#32)) true)
    (rdIR 0x40345f306dc9c883 0x3f90000000000000 (v# 1)
      (.note (.rem "The kernel on row k mod 128, eight words each, for cos a quarter turn on.") <|
       .let_ "i8" (.shl (.and (if c then .iadd (v# 1) (.word 32#32) else v# 1) (.word 127#32)) 3)
        (.rnd (.prim snapd (.tcons ksinIR .tnil)))))
    (.call (ps := [.f32]) far .dontCare g.body (.tcons (v# 1) .tnil) (params := ["x"])))

/-- The program, under the name of `g`. -/
def anyRowFn (c : Bool) (g : Fn1) (far : String) : Fn1 := ⟨g.name, anyRowIR c g far⟩

theorem anyRowFn_runM (m : Mode) (c : Bool) (g : Fn1) (far : String) (x : Binary32) :
    (anyRowFn c g far).runM m x =
      if dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then rndM m (snapdS (kerD m c x)) else g.runM m x := by
  unfold anyRowFn Fn1.runM anyRowIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  change (if dirIn _ then _ else _) = _
  by_cases h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [ite_eq_left h, ite_eq_left h, rdIR_evalM m _ _ _ _ _ x rfl]; cases c <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- The row kernel is faithful. -/
private theorem row_ulp (m : Mode) (c : Bool) {x : Binary32} (h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    F32.Fin32 (rndM m (snapdS (kerD m c x))) ∧
      |F32.val (rndM m (snapdS (kerD m c x))) - scpFun c (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (scpFun c (F32.val x)) := by
  obtain ⟨hx, -, -, hlo, hhi⟩ := dirIn_spec h
  obtain ⟨fy, h0, he⟩ := kerD_err m c hx hlo hhi
  have h1 : |scpFun c (F32.val x)| ≤ 1 := by
    cases c
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  rw [zpow_zero, one_mul]
  exact snap_faithful m fy (le_trans (by norm_num) h0) (h1.trans (by norm_num))
    (he.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

/-- **`sinf` is faithful in the mode** when `g` is. -/
theorem anyRowFn_sin {g : Fn1} {m : Mode} (hg : SinSpecFull (g.runM m) 0) (far : String) :
    SinSpecFull ((anyRowFn false g far).runM m) 0 := by
  rw [funext (anyRowFn_runM m false g far)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> dsimp only
  · split_ifs with h
    exacts [row_ulp m false h, hg.1 x hx]
  · rw [ite_eq_right fun h => hx (dirIn_spec h).1]; exact hg.2.1 x hx
  · rw [ite_eq_right fun h => by have := (dirIn_spec h).2.2.2.1; rw [h0, abs_zero] at this; norm_num at this]; exact hg.2.2 x hx h0

/-- **`cosf` is faithful in the mode** when `g` is. -/
theorem anyRowFn_cos {g : Fn1} {m : Mode} (hg : Cos.CosSpecFull (g.runM m) 0) (far : String) :
    Cos.CosSpecFull ((anyRowFn true g far).runM m) 0 := by
  rw [funext (anyRowFn_runM m true g far)]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> dsimp only
  · split_ifs with h
    exacts [row_ulp m true h, hg.1 x hx]
  · rw [ite_eq_right fun h => hx (dirIn_spec h).1]; exact hg.2 x hx

end Mathri.Sin.Row
