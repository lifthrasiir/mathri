/-
A faithful `tanf` with FMA in every rounding mode from one that is (`rowFn`): itself in round-to-nearest, and in the
directed modes, for `2^-12 ≤ |x| < 2^20`, the row kernel of `mathri_tanf_cr` in the caller's mode
(`Mathri.Tan.Row.kerT`) with a last rounding that is faithful in every mode (`Mathri.F64.snap_faithful`), with no axiom.
-/
module

public import Mathri.IR.RnDir
public import Mathri.Tan.Spec
public import Mathri.Tan.F32.AnyMode.RowDir
import Mathri.F64.Snap

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.IR Mathri.IR.Prim Mathri.F64 FloatLib.Floats
open Mathri.Sin.Row (rdIR rdIR_evalM dirIn dirIn_spec)

/-- The directed modes, over `g`. -/
def rowIR (g : Fn1) (far : String) : Exp [.f32] .f32 :=
  .note (.rem "The directed modes, 2^-12 <= |x| < 2^20, in the caller's mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x10000000#32)) true)
    (rdIR 0x40445f306dc9c883 0x3f80000000000000 (v# 1)
      (.note (.rem "i4 = 4*(k mod 128): first table entry of the row (4 coefficients per row).") <|
       .let_ "i4" (.shl (.and (v# 1) (.word 127#32)) 2) (.rnd (.prim snapd (.tcons ktanIR .tnil)))))
    (.call (ps := [.f32]) far .dontCare g.body (.tcons (v# 1) .tnil) (params := ["x"])))

/-- `g` in round-to-nearest, `rowIR` in the other modes. -/
def rowFn (g : Fn1) (far : String) : Fn1 := Fn1.rnDir g.name g.body (rowIR g far)

private theorem rowIR_runM (m : Mode) (g : Fn1) (far name : String) (x : Binary32) :
    (⟨name, rowIR g far⟩ : Fn1).runM m x =
      if dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then rndM m (snapdS (kerT m x)) else g.runM m x := by
  unfold Fn1.runM rowIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  change (if dirIn _ then _ else _) = _
  by_cases h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · rw [ite_eq_left h, ite_eq_left h, rdIR_evalM m _ _ _ _ _ x rfl]; rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- **The program is faithful in every rounding mode** when `g` is. -/
theorem rowFn_spec {g : Fn1} (hg : ∀ m, TanSpecFull (g.runM m) 0) (far : String) (m : Mode) :
    TanSpecFull ((rowFn g far).runM m) 0 := by
  by_cases hm : m = .nearest
  · rw [hm, rowFn, Fn1.rnDir_nearest]
    have := hg .nearest
    rwa [funext g.runM_nearest] at this
  rw [rowFn, Fn1.rnDir_runM _ _ _ hm, funext (rowIR_runM m g far g.name)]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> dsimp only <;> split_ifs with h
  · obtain ⟨-, -, -, hlo, hhi⟩ := dirIn_spec h
    obtain ⟨fy, he, h0, h1⟩ := kerT_err m hx hlo hhi
    rw [zpow_zero, one_mul]
    exact snap_faithful m fy (le_trans (by norm_num) h0) (h1.trans (by norm_num))
      (he.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  · exact (hg m).1 x hx
  · exact absurd (dirIn_spec h).1 hx
  · exact (hg m).2.1 x hx
  · have := (dirIn_spec h).2.2.2.1; rw [h0, abs_zero] at this; norm_num at this
  · exact (hg m).2.2 x hx h0

end Mathri.Tan.Row
