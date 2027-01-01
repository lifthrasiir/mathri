/-
The program of the binary64 `powm1` computes its model (`powm1Fn_run`).
-/
module

public import Mathri.Special.Powm1.F64.Fn
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.IR Mathri.F64 Mathri.F64.XLog Mathri.NoFma FloatLib.Floats Mathri.Pow Mathri.Log
open Mathri.Exp2 (E64Words)
open Mathri.Log2 (L64Words wMinN w1076 w1024 w2p52 l64KerN l64KerNIR l64KerNIR_eval)

/- The products of the tiny path, which is cold, are Dekker's in both builds. -/
attribute [local instance] FmaChoice.no

/-- The pool of the programs. -/
local notation "pool" => (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32)

attribute [local irreducible] ExecFloat.Binary.ofNatBits scaled mulDd XLog.near nearS pdEK pdMA pdTP l64KerN pdMagW dkP prodE

theorem logIR_eval (nf : Bool) (L : L64Words) {Γ : List Ty} (ax : BitVec 64) (ρ : Env Γ) :
    (logIR nf L).evalP pool (.cons ax ρ) = ((logP nf L ax).1, (logP nf L ax).2, ()) := by
  simp only [logIR, logP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval]

theorem midIR_eval (nf : Bool) (E : E64Words) {Γ : List Ty} (D th tl : Binary64) (ρ : Env Γ) :
    (midIR nf E).evalP pool (.cons tl (.cons th (.cons D ρ))) = mid nf E D th tl := by
  simp only [midIR, mid, t2s, Exp.evalP, Env.get, Env.pushT, List.reverseAux, pdEKIR_eval, pdMAIR_eval]

theorem nearCIR_eval (nf : Bool) {Γ : List Ty} (th tl : Binary64) (ρ : Env Γ) :
    (nearCIR nf).evalP pool (.cons tl (.cons th ρ)) = near nf th tl := by
  simp only [nearCIR, near, expPair, Exp.evalP, Env.get, pdTPIR_eval, nearIR_eval]

private theorem mulDd_run (x h l : Binary64) :
    mulDdIR.evalP pool (.cons l (.cons h (.cons x .nil))) = mulDd x h l := by
  simp only [mulDdIR, mulDd, prodECall_eval, Exp.evalP, Env.get]

attribute [local irreducible] mulDdIR in
private theorem scaled_run (nm : String) (x h l : Binary64) :
    (scaledIR nm).evalP pool (.cons l (.cons h (.cons x .nil))) = scaled x h l := by
  simp only [scaledIR, scaled, sscaleIR, sscale, XLog.nearIR_eval, mulDd_run, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, d64]

private theorem tinyIR_eval (nf : Bool) (L : L64Words) (ax : BitVec 64) (y : Binary64) :
    (tinyIR nf L).evalP pool (.cons y (.cons ax .nil)) = tiny nf L ax y := by
  simp only [tinyIR, tiny, natPair, Exp.evalP, Env.get, Env.pushT, List.reverseAux, logIR_eval, scaled_run, dkPCall_eval]

private theorem pdCall_run (nf : Bool) (name : String) (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64)
    (y : Exp Γ .f64) (ρ : Env Γ) :
    (pdCallIR nf name L E ax y).evalP pool ρ = pdMagW nf L E (ax.evalP pool ρ) (y.evalP pool ρ) :=
  pdCallIR_ok name L E ax y ρ

private theorem farIR_eval (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y D : Binary64) :
    (farIR nf L E).evalP pool (.cons D (.cons y (.cons ax .nil))) = far nf L E ax y D := by
  simp only [farIR, far, Exp.evalP, Env.get, pdCall_run]

private theorem farC_eval (nf : Bool) (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64)
    (y D : Exp Γ .f64) (ρ : Env Γ) :
    (farC nf L E ax y D).evalP pool ρ = far nf L E (ax.evalP pool ρ) (y.evalP pool ρ) (D.evalP pool ρ) := by
  rw [← farIR_eval]; rfl

private theorem coreIR_eval (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (y D : Binary64) :
    (coreIR nf L E).evalP pool (.cons D (.cons y (.cons ax .nil))) = core nf L E ax y D := by
  simp only [coreIR, core, Exp.evalP, Env.get, Env.pushT, List.reverseAux, logIR_eval, pdTPIR_eval,
    midIR_eval, nearCIR_eval, tinyIR_eval, farC_eval]

private theorem coreC_eval (nf : Bool) (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64)
    (y D : Exp Γ .f64) (ρ : Env Γ) :
    (coreC nf L E ax y D).evalP pool ρ = core nf L E (ax.evalP pool ρ) (y.evalP pool ρ) (D.evalP pool ρ) := by
  rw [← coreIR_eval]; rfl

private theorem coldIR_eval (x y : Binary64) : coldIR.evalP pool (.cons y (.cons x .nil)) = cold x y := by
  have h := powIR_eval (mag := fun _ _ => .word 0#64) (magF := noMag) (fun _ _ _ => rfl) x y
  unfold coldIR cold
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux] at h ⊢
  rw [h]; rfl

private theorem coldC_eval {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) :
    (coldC x y).evalP pool ρ = cold (x.evalP pool ρ) (y.evalP pool ρ) := by
  rw [← coldIR_eval]; rfl

theorem slowIR_eval (nf : Bool) (L : L64Words) (E : E64Words) (x y : Binary64) :
    (slowIR nf L E).evalP pool (.cons y (.cons x .nil)) = slow nf L E x y := by
  simp only [slowIR, slow, pwIR, pw, Exp.evalP, Env.get, coreC_eval, farC_eval, coldC_eval, yNotIntDIR_eval, yOddDIR_eval]

theorem powm1Fn_run (nf : Bool) (L : L64Words) (E : E64Words) (name : String) (x y : Binary64) :
    (powm1Fn nf L E name).run x y = powm1F nf L E x y := by
  have h := slowIR_eval nf L E x y
  unfold powm1Fn Fn2D.run powm1IR powm1F
  simp only [Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, coreC_eval] at h ⊢
  rw [h]

end Mathri.Special.Powm1.F64
