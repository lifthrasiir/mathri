/-
The programs of `mathri_asinf_cr` and `mathri_acosf_cr` on the square-root reduction
(`Mathri.Atan.asinSqCFn`, `Mathri.Atan.acosSqCFn`) compute their models `asinSqCF`, `acosSqCF`
in every mode (`asinSqCFn_runM`, `acosSqCFn_runM`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.SqFn

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats Mathri.Atan.F64.P0.SqData
open Mathri.F32 (wordOf)

/-! ## The programs compute the models -/

variable (nf : Bool)

section
variable (m : Mode) {Γ : List Ty}

set_option maxRecDepth 20000 in
private theorem asqPolyIR_evalM (w : Binary64) (ρ : Env Γ) :
    (asqPolyIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) =
      asqPolyM m w := by
  simp only [asqPolyIR, asqPolyM, Exp.evalM, Env.get, fma64M, mul64M, f64w]

private theorem asqApproxIR_evalM (w : Binary64) (ρ : Env Γ) :
    (asqApproxIR nf (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) =
      asqApprox nf m w := by
  cases nf
  · exact asqPolyIR_evalM m w ρ
  · rfl

set_option maxRecDepth 20000 in
private theorem asqKerIR_evalM (K C : Binary64) (ax : BitVec 32) (ρ : Env Γ) :
    (asqKerIR nf (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons C (.cons K (.cons ax ρ))) = asqKerM nf m K C ax := by
  cases nf <;> simp only [asqKerIR, asqMAIR, Exp.evalM, Env.get, asqApproxIR_evalM]
  all_goals unfold asqKerM
  all_goals rw [show decide (ax.toNat < (0x3f000000#32).toNat) = asqLo ax from rfl]
  all_goals cases asqLo ax <;> rfl

set_option maxRecDepth 20000 in
private theorem asqAsinKerIR_evalM (ux : BitVec 32) (ρ : Env Γ) :
    (asqAsinKerIR nf (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) = asqAsinKerM nf m ux := by
  simp only [asqAsinKerIR, asqTabKerIR, Exp.evalM, Env.get, asqKerIR_evalM]
  unfold asqAsinKerM asqAsinK asqAsinC
  rw [show decide ((ux &&& 0x7fffffff#32).toNat < (0x3f000000#32).toNat) =
    asqLo (ux &&& 0x7fffffff#32) from rfl,
    show decide (ux.toNat < (0x80000000#32).toNat) = asqPos ux from rfl]
  cases asqLo (ux &&& 0x7fffffff#32) <;> cases asqPos ux <;> rfl

set_option maxRecDepth 20000 in
private theorem asqAcosKerIR_evalM (ux : BitVec 32) (ρ : Env Γ) :
    (asqAcosKerIR nf (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) = asqAcosKerM nf m ux := by
  simp only [asqAcosKerIR, asqTabKerIR, Exp.evalM, Env.get, asqKerIR_evalM]
  unfold asqAcosKerM asqAcosK asqAcosC
  rw [show decide ((ux &&& 0x7fffffff#32).toNat < (0x3f000000#32).toNat) =
    asqLo (ux &&& 0x7fffffff#32) from rfl,
    show decide (ux.toNat < (0x80000000#32).toNat) = asqPos ux from rfl]
  cases asqLo (ux &&& 0x7fffffff#32) <;> cases asqPos ux <;> rfl

end

private theorem asqSgnIR_evalM (m : Mode) {Γ : List Ty} (y : Exp (.u32 :: Γ) .f64)
    (ux : BitVec 32) (ρ : Env Γ) :
    (acpSgnIR y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      acpSgn ux (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  simp only [acpSgnIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpSgn
  rfl

/-- `Mathri.CellPoly.cpExcIR_evalM`, with no exception also without a hash. -/
private theorem asqExcIR_evalM (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ cpHashOK H E = true) (k : Exp [.u32, .f32] .f32) (ux : BitVec 32)
    (x : Binary32) :
    (cpExcIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      cpExc m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rcases hok with rfl | hok
  · rfl
  · exact cpExcIR_evalM m hok k ux x

/-- **`asinf` in the mode `m` is its model.** -/
theorem asinSqCFn_runM (m : Mode) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (asinSqCFn nf E H name).runM m x = asinSqCF nf m E x := by
  unfold asinSqCFn Fn1.runM asinSqCIR asinSqCF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, asqExcIR_evalM m hok, asqSgnIR_evalM,
    asqAsinKerIR_evalM]
  rfl

/-- **`acosf` in the mode `m` is its model.** -/
theorem acosSqCFn_runM (m : Mode) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (acosSqCFn nf E H name).runM m x = acosSqCF nf m E x := by
  unfold acosSqCFn Fn1.runM acosSqCIR acosSqCF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, asqExcIR_evalM m hok, asqAcosKerIR_evalM]
  rfl

end Mathri.Atan
