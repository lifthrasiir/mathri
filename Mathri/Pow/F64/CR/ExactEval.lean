/-
The exact path of the correctly rounded binary64 `pow` computes its models: where `pxOK` passes,
`pxIR` returns `pxWd` (`pxIR_eval`), and it fails exactly where `pxOK` does not pass
(`pxIR_fails`).
-/
module

public import Mathri.Pow.F64.CR.Exact
-- `Exp.evalP`'s equations, generated there (about 9 s in a module that generates them itself)
import Mathri.Pow.F64.Fn

@[expose] public section

namespace Mathri.Pow

open Mathri.IR FloatLib.Floats

section
variable (pool : Nat → Binary32)

private theorem bite_and (a b : Bool) : (if a = true then b else false) = (a && b) := by cases a <;> rfl
private theorem bite_nand (a b : Bool) : (if a = true then false else b) = (!a && b) := by cases a <;> rfl
private theorem bite_or (a b : Bool) : (if a = true then true else b) = (a || b) := by cases a <;> rfl
private theorem px_F : decide ((0#64 : BitVec 64).toNat < (0#64 : BitVec 64).toNat) = false := by decide
private theorem px_T : decide ((0#64 : BitVec 64) = 0#64) = true := by decide

private theorem pxStripGo_eval : ∀ (ss : List ℕ) {Γ : List Ty} (ρ : Env Γ) (m e : BitVec 64),
    (pxStripGo ss).evalP pool (.cons e (.cons m ρ)) =
      ((pxStripW ss m e).1, ((pxStripW ss m e).2, ()))
  | [], _, _, _, _ => rfl
  | s :: ss, _, ρ, m, e => by
    exact pxStripGo_eval ss (Γ := .u64 :: .u64 :: _) (.cons e (.cons m ρ)) _ _

theorem pxStripIR_eval {Γ : List Ty} (ρ : Env Γ) (m e : Exp Γ .u64) :
    (pxStripIR m e).evalP pool ρ =
      ((pxStripW pxShifts (m.evalP pool ρ) (e.evalP pool ρ)).1,
        ((pxStripW pxShifts (m.evalP pool ρ) (e.evalP pool ρ)).2, ())) := by
  exact pxStripGo_eval pool pxShifts (Γ := []) .nil _ _

private theorem pxIsqStepIR_eval {Γ : List Ty} (ρ : Env Γ) (s r c : Exp Γ .u64) :
    (pxIsqStepIR s r c).evalP pool ρ = pxIsqStep (s.evalP pool ρ) (r.evalP pool ρ) (c.evalP pool ρ) := by
  rfl

private theorem pxIsqGo_eval {Γ : List Ty} (ρ : Env Γ) (r : Exp Γ .u64) :
    ∀ (bs : List ℕ) (s : Exp Γ .u64),
      (pxIsqGo r bs s).evalP pool ρ = pxIsqW (r.evalP pool ρ) bs (s.evalP pool ρ)
  | [], _ => rfl
  | b :: bs, s => by
    simp only [pxIsqGo, pxIsqW]
    rw [pxIsqGo_eval ρ r bs, pxIsqStepIR_eval]
    rfl

private theorem pxIsqIR_eval {Γ : List Ty} (ρ : Env Γ) (r : Exp Γ .u64) :
    (pxIsqIR r).evalP pool ρ = pxIsq (r.evalP pool ρ) :=
  pxIsqGo_eval pool (Γ := [.u64]) (.cons (r.evalP pool ρ) .nil) (v# 0) pxBits (.word 0#64)

private theorem pxMStepIR_eval {Γ : List Ty} (ρ : Env Γ) (m n r j : Exp Γ .u64) :
    (pxMStepIR m n r j).evalP pool ρ =
      pxMStep (m.evalP pool ρ) (n.evalP pool ρ) (r.evalP pool ρ) (j.evalP pool ρ) := by
  rfl

private theorem pxMulGo_eval {Γ : List Ty} (ρ : Env Γ) (n r : Exp Γ .u64) :
    ∀ (js : List ℕ) (m : Exp Γ .u64),
      (pxMulGo n r js m).evalP pool ρ = pxMulW (n.evalP pool ρ) (r.evalP pool ρ) js (m.evalP pool ρ)
  | [], _ => rfl
  | j :: js, m => by
    simp only [pxMulGo, pxMulW]
    rw [pxMulGo_eval ρ n r js, pxMStepIR_eval]
    rfl

/-! ## Failures through fail-free values -/

private theorem eval_let {nm : String} {Γ : List Ty} {s t : Ty} (e : Exp Γ s)
    (body : Exp (s :: Γ) t) (ρ : Env Γ) :
    (Exp.let_ nm e body).evalP pool ρ = body.evalP pool (.cons (e.evalP pool ρ) ρ) := rfl

private theorem fails_let {nm : String} {Γ : List Ty} {s t : Ty} {e : Exp Γ s}
    {body : Exp (s :: Γ) t}
    (h : e.hasFail = false) (ρ : Env Γ) :
    (Exp.let_ nm e body).failsP pool ρ = body.failsP pool (.cons (e.evalP pool ρ) ρ) := by
  simp only [Exp.failsP, Exp.failsP_of_hasFail pool e h ρ, Bool.false_or]

private theorem fails_unpack {Γ ts : List Ty} {t : Ty} {e : Exp Γ (.tup ts)} {body : Exp (ts.reverseAux Γ) t}
    (h : e.hasFail = false) (ρ : Env Γ) :
    (Exp.unpack e body).failsP pool ρ = body.failsP pool (Env.pushT (e.evalP pool ρ) ρ) := by
  simp only [Exp.failsP, Exp.failsP_of_hasFail pool e h ρ, Bool.false_or]

private theorem fails_ite {Γ : List Ty} {t : Ty} {c : Exp Γ .bool} {a b : Exp Γ t}
    (h : c.hasFail = false) (ρ : Env Γ) :
    (Exp.ite c a b).failsP pool ρ =
      if c.evalP pool ρ then a.failsP pool ρ else b.failsP pool ρ := by
  simp only [Exp.failsP, Exp.failsP_of_hasFail pool c h ρ, Bool.false_or]

private theorem fails_ite_fail {Γ ps : List Ty} {t : Ty} {c : Exp Γ .bool} {a : Exp Γ t}
    {args : Exp Γ (.tup ps)} (hc : c.hasFail = false) (ha : a.hasFail = false) (ρ : Env Γ) :
    (Exp.ite c a (.fail args)).failsP pool ρ = !(c.evalP pool ρ) := by
  rw [fails_ite pool hc, Exp.failsP_of_hasFail pool a ha ρ]
  cases c.evalP pool ρ <;> rfl

private theorem eval_ite_fail {Γ ps : List Ty} {t : Ty} {c : Exp Γ .bool} {a : Exp Γ t}
    {args : Exp Γ (.tup ps)} (ρ : Env Γ) (h : c.evalP pool ρ = true) :
    (Exp.ite c a (.fail args)).evalP pool ρ = a.evalP pool ρ := by
  simp only [Exp.evalP, h, ite_true]

private theorem pxRT_length : pxRT.length = 64 := rfl

/-! ## The two cases -/

/-- The context `[sy, ey, my, ex, mx, wy, y, ax]` above `ρ`. -/
abbrev pxEnv8T {Γ : List Ty} (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64)
    (ρ : Env Γ) : Env (PxCtx8 Γ) :=
  .cons sy (.cons ey (.cons my (.cons ex (.cons mx (.cons wy (.cons y (.cons ax ρ)))))))

/-- The context `[sy, ey, my, ex, mx, wy, y, ax]`. -/
abbrev pxEnv8 (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64) :
    Env [.u64, .u64, .u64, .u64, .u64, .u64, .f64, .u64] :=
  pxEnv8T sy ey my ex mx wy y ax .nil

/-- The context of the general case's test, from `Q`, above `ρ`. -/
abbrev pxEnvBT {Γ : List Ty} (Q : PxQ) (sy ey my ex mx wy : BitVec 64) (y : Binary64)
    (ax : BitVec 64) (ρ : Env Γ) : Env (PxCtxBT Γ) :=
  .cons Q.B (.cons Q.A (.cons Q.m (.cons Q.t (.cons Q.r5 (.cons Q.r4 (.cons Q.r3 (.cons Q.r2
    (.cons Q.r1 (.cons Q.kk (.cons Q.n (pxEnv8T sy ey my ex mx wy y ax ρ)))))))))))

/-- The context of the general case's test, from `Q`. -/
abbrev pxEnvB (Q : PxQ) (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64) :
    Env PxCtxB :=
  pxEnvBT Q sy ey my ex mx wy y ax .nil

set_option maxRecDepth 10000 in
private theorem pxCondA_eval (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64) :
    pxCondA.evalP pool (pxEnv8 sy ey my ex mx wy y ax) = pxOKA sy ey my ex := by
  simp only [pxCondA, Exp.evalP, Env.get, bite_and]
  rfl

set_option maxRecDepth 10000 in
/-- The general case's test computes `pxOKBW`, around its last checks. -/
theorem pxCondBW_eval {Γ : List Ty} (fin : Exp (PxCtxBT Γ) .bool)
    (Q : PxQ) (sy ey my ex mx wy : BitVec 64)
    (y : Binary64) (ax : BitVec 64) (ρ : Env Γ) :
    (pxCondBW fin).evalP pool (pxEnvBT Q sy ey my ex mx wy y ax ρ) =
      pxOKBW sy ey my Q mx (fin.evalP pool (pxEnvBT Q sy ey my ex mx wy y ax ρ)) := by
  simp only [pxCondBW, pxRootOKIR, Exp.evalP, Env.get, bite_and, bite_nand, pxRT_length]
  rfl

set_option maxRecDepth 10000 in
private theorem pxCondB_eval (Q : PxQ) (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64) :
    pxCondB.evalP pool (pxEnvB Q sy ey my ex mx wy y ax) = pxOKB sy ey my Q mx := by
  rw [pxCondB, pxCondBW_eval]
  simp only [Exp.evalP, Env.get, bite_and, bite_or]
  rfl

private theorem pxRootIR_eval {Γ : List Ty} (ρ : Env Γ) (kk r : Exp Γ .u64) (i : ℕ) :
    (pxRootIR kk r i).evalP pool ρ = pxRoot (kk.evalP pool ρ) i (r.evalP pool ρ) := by
  simp only [pxRootIR, Exp.evalP, pxIsqIR_eval]
  rfl

set_option maxRecDepth 10000 in
/-- The quantities of the general case are `pxQ`'s. -/
theorem pxLetsB_eval {Γ : List Ty} (F : Exp (PxCtxBT Γ) .u64) (sy ey my ex mx wy : BitVec 64)
    (y : Binary64) (ax : BitVec 64) (ρ : Env Γ) :
    (pxLetsB F).evalP pool (pxEnv8T sy ey my ex mx wy y ax ρ) =
      F.evalP pool (pxEnvBT (pxQ mx ex my ey) sy ey my ex mx wy y ax ρ) := by
  unfold pxLetsB
  rw [eval_let, eval_let, eval_let, eval_let, eval_let, eval_let, eval_let, eval_let, eval_let,
    eval_let, eval_let]
  refine congrArg (F.evalP pool) ?_
  simp only [Exp.evalP, Env.get, pxRootIR_eval, pxMulGo_eval]
  rfl

set_option maxRecDepth 10000 in
theorem pxLetsB_fails {Γ : List Ty} (F : Exp (PxCtxBT Γ) .u64) (sy ey my ex mx wy : BitVec 64)
    (y : Binary64) (ax : BitVec 64) (ρ : Env Γ) :
    (pxLetsB F).failsP pool (pxEnv8T sy ey my ex mx wy y ax ρ) =
      F.failsP pool (pxEnvBT (pxQ mx ex my ey) sy ey my ex mx wy y ax ρ) := by
  unfold pxLetsB
  rw [fails_let pool rfl, fails_let pool rfl, fails_let pool rfl, fails_let pool rfl,
    fails_let pool rfl, fails_let pool rfl, fails_let pool rfl, fails_let pool rfl,
    fails_let pool rfl, fails_let pool rfl, fails_let pool rfl]
  refine congrArg (F.failsP pool) ?_
  simp only [Exp.evalP, Env.get, pxRootIR_eval, pxMulGo_eval]
  rfl

private theorem pxBodyB_fails (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64) :
    pxBodyB.failsP pool (pxEnv8 sy ey my ex mx wy y ax) = !pxOKB sy ey my (pxQ mx ex my ey) mx := by
  rw [pxBodyB, pxLetsB_fails, pxTailB, fails_ite_fail pool rfl rfl, pxCondB_eval]

private theorem pxBodyB_eval (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64)
    (h : pxOKB sy ey my (pxQ mx ex my ey) mx = true) :
    pxBodyB.evalP pool (pxEnv8 sy ey my ex mx wy y ax) =
      (((pxQ mx ex my ey).A - (pxQ mx ex my ey).B) <<< 52) +
        (((pxQ mx ex my ey).m >>> 1) + (((pxQ mx ex my ey).m >>> 1) &&& 1#64)) := by
  rw [pxBodyB, pxLetsB_eval, pxTailB, eval_ite_fail pool _ (by rw [pxCondB_eval]; exact h)]
  rfl

private theorem pxBodyA_fails (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64) :
    pxBodyA.failsP pool (pxEnv8 sy ey my ex mx wy y ax) = !pxOKA sy ey my ex := by
  rw [pxBodyA, fails_ite_fail pool rfl rfl, pxCondA_eval]

private theorem pxBodyA_eval (sy ey my ex mx wy : BitVec 64) (y : Binary64) (ax : BitVec 64)
    (h : pxOKA sy ey my ex = true) :
    pxBodyA.evalP pool (pxEnv8 sy ey my ex mx wy y ax) = 0#64 := by
  rw [pxBodyA, eval_ite_fail pool _ (by rw [pxCondA_eval]; exact h)]
  rfl

/-! ## The exact path -/

private theorem pxSplit_fails (X Y : BitVec 64 × BitVec 64) (wy : BitVec 64) (y : Binary64) (ax : BitVec 64) :
    pxSplitIR.failsP pool (pxEnv8 (wy >>> 63) Y.2 Y.1 X.2 X.1 wy y ax) =
      !(if decide (X.1 = 1#64) then pxOKA (wy >>> 63) Y.2 Y.1 X.2
        else pxOKB (wy >>> 63) Y.2 Y.1 (pxQ X.1 X.2 Y.1 Y.2) X.1) := by
  rw [pxSplitIR, fails_ite pool rfl, pxBodyA_fails, pxBodyB_fails, apply_ite (fun b => !b)]
  rfl

private theorem pxSplit_eval (X Y : BitVec 64 × BitVec 64) (wy : BitVec 64) (y : Binary64) (ax : BitVec 64)
    (h : (if decide (X.1 = 1#64) then pxOKA (wy >>> 63) Y.2 Y.1 X.2
        else pxOKB (wy >>> 63) Y.2 Y.1 (pxQ X.1 X.2 Y.1 Y.2) X.1) = true) :
    pxSplitIR.evalP pool (pxEnv8 (wy >>> 63) Y.2 Y.1 X.2 X.1 wy y ax) =
      if decide (X.1 = 1#64) then 0#64
      else ((pxQ X.1 X.2 Y.1 Y.2).A - (pxQ X.1 X.2 Y.1 Y.2).B) <<< 52 +
        (((pxQ X.1 X.2 Y.1 Y.2).m >>> 1) + (((pxQ X.1 X.2 Y.1 Y.2).m >>> 1) &&& 1#64)) := by
  by_cases hA : X.1 = 1#64
  · simp only [hA, decide_true, ite_true] at h ⊢
    simp only [pxSplitIR, Exp.evalP, Env.get, decide_true]
    exact pxBodyA_eval pool _ _ _ _ _ _ _ _ h
  · simp only [hA, decide_false, Bool.false_eq_true, ite_false] at h ⊢
    simp only [pxSplitIR, Exp.evalP, Env.get, hA, decide_false, Bool.false_eq_true, ite_false]
    exact pxBodyB_eval pool _ _ _ _ _ _ _ _ h

private theorem eval_unpack {Γ ts : List Ty} {t : Ty} (e : Exp Γ (.tup ts)) (body : Exp (ts.reverseAux Γ) t)
    (ρ : Env Γ) : (Exp.unpack e body).evalP pool ρ = body.evalP pool (Env.pushT (e.evalP pool ρ) ρ) :=
  rfl

/-- The context `[ey, my, ex, mx, wy, y, ax]` from the words of `x` and `y`, above `ρ`. -/
abbrev pxEnv7 {Γ : List Ty} (ax : BitVec 64) (y : Binary64) (ρ : Env Γ) : Env (PxCtx7 Γ) :=
  .cons (pxYS (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).2
    (.cons (pxYS (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).1
    (.cons (pxXS ax).2 (.cons (pxXS ax).1
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) (.cons y (.cons ax ρ))))))

/-- The context `[ex, mx, wy, y, ax]` from the words of `x` and `y`, above `ρ`. -/
abbrev pxEnv5 {Γ : List Ty} (ax : BitVec 64) (y : Binary64) (ρ : Env Γ) :
    Env (.u64 :: .u64 :: .u64 :: .f64 :: .u64 :: Γ) :=
  .cons (pxXS ax).2 (.cons (pxXS ax).1
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) (.cons y (.cons ax ρ))))

private theorem pxPreY_eval {Γ : List Ty} (F : Exp (PxCtx7 Γ) .u64) (ax : BitVec 64)
    (y : Binary64) (ρ : Env Γ) :
    (pxPreY F).evalP pool (pxEnv5 ax y ρ) = F.evalP pool (pxEnv7 ax y ρ) := by
  simp only [pxPreY, Exp.evalP]
  erw [pxStripIR_eval]
  rfl

private theorem pxPreY_fails {Γ : List Ty} (F : Exp (PxCtx7 Γ) .u64) (ax : BitVec 64)
    (y : Binary64) (ρ : Env Γ) :
    (pxPreY F).failsP pool (pxEnv5 ax y ρ) = F.failsP pool (pxEnv7 ax y ρ) := by
  simp only [pxPreY, Exp.failsP]
  erw [Exp.failsP_of_hasFail pool (pxStripIR _ _) rfl, pxStripIR_eval]
  rfl

theorem pxPre_eval {Γ : List Ty} (F : Exp (PxCtx7 Γ) .u64) (ax : BitVec 64) (y : Binary64)
    (ρ : Env Γ) : (pxPre F).evalP pool (.cons y (.cons ax ρ)) =
        F.evalP pool (pxEnv7 ax y ρ) := by
  simp only [pxPre, Exp.evalP]
  rw [pxStripIR_eval, ← pxPreY_eval]
  rfl

theorem pxPre_fails {Γ : List Ty} (F : Exp (PxCtx7 Γ) .u64) (ax : BitVec 64) (y : Binary64)
    (ρ : Env Γ) : (pxPre F).failsP pool (.cons y (.cons ax ρ)) =
        F.failsP pool (pxEnv7 ax y ρ) := by
  simp only [pxPre, Exp.failsP, Bool.false_or]
  rw [Exp.failsP_of_hasFail pool (pxStripIR _ _) rfl, pxStripIR_eval, ← pxPreY_fails]
  rfl

/-- **The exact path fails exactly where `pxOK` does not pass.** -/
theorem pxIR_fails (ax : BitVec 64) (y : Binary64) :
    pxIR.failsP pool (.cons y (.cons ax .nil)) = !pxOK ax y := by
  rw [pxIR, pxPre_fails, fails_let pool rfl]
  exact pxSplit_fails pool (pxXS ax) _ _ y ax

/-- **Where `pxOK` passes, the exact path returns `pxWd`.** -/
theorem pxIR_eval (ax : BitVec 64) (y : Binary64) (h : pxOK ax y = true) :
    pxIR.evalP pool (.cons y (.cons ax .nil)) = pxWd ax y := by
  rw [pxIR, pxPre_eval, eval_let]
  exact pxSplit_eval pool (pxXS ax) _ _ y ax h

end

end Mathri.Pow
