/-
Evaluation of a program step by step: each `let` with its value named, each `ite` with its proposition. The
kernel then checks one small equation per step, where unfolding a whole program repeats the value of a `let`
wherever it is read. For the proofs of the binary64 `hypot`.
-/
module

public import Mathri.Hypot.F64.CR.KernelFn

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

variable {Γ : List Ty} {ρ : Env Γ}

theorem let_step {a t : Ty} {nm : String} {e : Exp Γ a} {b : Exp (a :: Γ) t} {v : a.denote} {w : t.denote}
    (he : e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = v)
    (hb : b.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = w) :
    (Exp.let_ nm e b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = w := by
  subst he; exact hb

theorem note_step {t : Ty} {n : Note} {e : Exp Γ t} {w : t.denote}
    (h : e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = w) :
    (Exp.note n e).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = w := h

theorem ite_step {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t} {p : Prop} [Decidable p] {v w : t.denote}
    (hc : c.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = decide p)
    (ha : a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = v)
    (hb : b.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = w) :
    (Exp.ite c a b).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = if p then v else w := by
  subst ha hb
  rw [Exp.evalP, hc]
  exact if_congr decide_eq_true_iff rfl rfl

/-- A call of two arguments, for any body: the kernel does not look into it. -/
theorem call2_step {t : Ty} {names : List String} {nm : String} {i : Inline} {body : Exp [.f64, .f64] t}
    (x y : Exp Γ .f64) :
    (Exp.call (ps := [.f64, .f64]) (params := names) nm i body (.tcons x (.tcons y .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) := rfl

theorem sqErrIR_eval (nf : Bool) (a p : Exp Γ .f64) {A : Binary64}
    (ha : a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = A)
    (hp : p.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = A * A) :
    (sqErrIR nf a p).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = sqErr nf A := by
  subst ha
  cases nf
  · simp only [sqErrIR, sqErr, Exp.evalP, hp]
  · exact dkCall_eval a p ρ hp

theorem rhoIR_eval (nf : Bool) (a r : Exp Γ .f64) {A R : Binary64}
    (ha : a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = A)
    (hr : r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = R) :
    (rhoIR nf a r).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = rhoF nf A R := by
  subst ha hr
  cases nf
  · rfl
  · simp only [rhoIR, rhoF, Exp.evalP]
    rw [dkCall_eval a (.mul64 a a) ρ rfl]

/-- The rest of the sum of the squares, as the kernels write it. -/
theorem sqE_eval (nf : Bool) {X Y : Binary64} {vX vY vP vQ vr : Exp Γ .f64}
    (hX : vX.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = X)
    (hY : vY.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = Y)
    (hP : vP.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = X * X)
    (hQ : vQ.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = Y * Y)
    (hr : vr.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = sqR X Y) :
    (Exp.add64 (.sub64 vQ (.sub64 vr vP)) (.add64 (sqErrIR nf vX vP) (sqErrIR nf vY vQ))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) ρ = sqE nf X Y := by
  simp only [Exp.evalP, hP, hQ, hr, sqErrIR_eval nf vX vP hX hP, sqErrIR_eval nf vY vQ hY hQ]
  rfl

end Mathri.Hypot.F64
