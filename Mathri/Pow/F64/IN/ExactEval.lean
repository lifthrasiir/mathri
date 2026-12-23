/-
The exact check of `pow_in` computes its model: where `pxvOK` passes, `pxvIR` returns the accurate
path's word `aw`, else `0` (`pxvIR_eval`), and it fails exactly where `pxvOK` does not pass
(`pxvIR_fails`).
-/
module

public import Mathri.Pow.F64.IN.Exact
public import Mathri.Pow.F64.CR.ExactEval
-- `Exp.evalP`'s equations, generated there
import Mathri.Pow.F64.Fn

@[expose] public section

namespace Mathri.Pow

open Mathri.IR FloatLib.Floats

section
variable (pool : Nat → Binary32)

private theorem bite_and (a b : Bool) : (if a = true then b else false) = (a && b) :=
  by cases a <;> rfl
private theorem bite_nand (a b : Bool) : (if a = true then false else b) = (!a && b) :=
  by cases a <;> rfl
private theorem bite_or (a b : Bool) : (if a = true then true else b) = (a || b) :=
  by cases a <;> rfl

/-- The context `[ez, mz, L, y, ax, aw]` under `pxPre`. -/
abbrev pxvEnvT (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) : Env PxvTail :=
  .cons (pxXS (pxvL aw)).2 (.cons (pxXS (pxvL aw)).1 (.cons (pxvL aw) (.cons y (.cons ax
    (.cons aw .nil)))))

/-- The context `[sy, ey, my, ex, mx, wy, y, ax, ez, mz, L, y, ax, aw]`. -/
abbrev pxvEnv8 (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) : Env (PxCtx8 PxvTail) :=
  pxEnv8T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) >>> 63)
    (pxYS (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).2
    (pxYS (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).1 (pxXS ax).2 (pxXS ax).1
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) y ax (pxvEnvT ax y aw)

set_option maxRecDepth 10000 in
private theorem pxvCondA_eval (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) :
    pxvCondA.evalP pool (pxvEnv8 ax y aw) =
      pxvOKA (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) >>> 63)
        (pxYS (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).2
        (pxYS (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).1 (pxXS ax).2
        (pxXS (pxvL aw)).1 (pxXS (pxvL aw)).2 := by
  simp only [pxvCondA, Exp.evalP, Env.get, bite_and, bite_or]
  unfold pxvOKA pxvP pxvK pxvN pxD
  rfl

set_option maxRecDepth 10000 in
private theorem pxvBody_eval (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) :
    pxvSplitIR.evalP pool (pxvEnv8 ax y aw) = if pxvOK ax y aw then aw else 0#64 := by
  unfold pxvOK
  simp only
  by_cases hA : (pxXS ax).1 = 1#64
  · simp only [pxvSplitIR, Exp.evalP, Env.get, hA, decide_true, ite_true, pxvBodyA]
    rw [pxvCondA_eval]
    rfl
  · simp only [pxvSplitIR, Exp.evalP, Env.get, hA, decide_false, Bool.false_eq_true, ite_false,
      pxvBodyB]
    erw [pxLetsB_eval]
    simp only [pxvTailB, pxvCondB, Exp.evalP]
    erw [pxCondBW_eval]
    simp only [Exp.evalP, Env.get, bite_and]
    rfl

set_option maxRecDepth 10000 in
private theorem pxvBody_fails (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) :
    pxvSplitIR.failsP pool (pxvEnv8 ax y aw) = !pxvOK ax y aw := by
  unfold pxvOK
  simp only
  by_cases hA : (pxXS ax).1 = 1#64
  · simp only [pxvSplitIR, Exp.failsP, Exp.evalP, Env.get, hA, decide_true, ite_true, pxvBodyA,
      Bool.false_or]
    rw [Exp.failsP_of_hasFail pool pxvCondA rfl, Bool.false_or, pxvCondA_eval]
    cases pxvOKA _ _ _ _ _ _ <;> rfl
  · simp only [pxvSplitIR, Exp.failsP, Exp.evalP, Env.get, hA, decide_false, Bool.false_eq_true,
      ite_false, pxvBodyB, Bool.false_or]
    erw [pxLetsB_fails]
    simp only [pxvTailB, Exp.failsP]
    rw [Exp.failsP_of_hasFail pool pxvCondB rfl, Bool.false_or]
    simp only [pxvCondB]
    erw [pxCondBW_eval]
    simp only [Exp.evalP, Env.get, bite_and]
    unfold pxvOKB
    cases pxOKBW _ _ _ _ _ _ <;> rfl

private theorem pxvPre_env (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) :
    (Env.pushT ((pxStripIR (Γ := [.u64, .f64, .u64, .u64])
      (.ite (.eq (.shr (v# 0) 52) (.word 0#64)) (v# 0)
        (.or (.and (v# 0) (.word pxM52)) (.word 0x0010000000000000#64)))
      (.ite (.eq (.shr (v# 0) 52) (.word 0#64)) (.word 1#64) (.shr (v# 0) 52))).evalP pool
        (.cons (pxvL aw) (.cons y (.cons ax (.cons aw .nil)))))
      (.cons (pxvL aw) (.cons y (.cons ax (.cons aw .nil)))) : Env PxvTail) = pxvEnvT ax y aw := by
  rw [pxStripIR_eval]
  rfl

/-- **Where `pxvOK` passes, the check returns `aw`**, else `0`. -/
theorem pxvIR_eval (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) :
    pxvIR.evalP pool (.cons y (.cons ax (.cons aw .nil))) = if pxvOK ax y aw then aw else 0#64 := by
  simp only [pxvIR, Exp.evalP]
  erw [pxvPre_env]
  erw [pxPre_eval]
  exact pxvBody_eval pool ax y aw

/-- **The check fails exactly where `pxvOK` does not pass.** -/
theorem pxvIR_fails (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) :
    pxvIR.failsP pool (.cons y (.cons ax (.cons aw .nil))) = !pxvOK ax y aw := by
  simp only [pxvIR, Exp.failsP, Exp.evalP, Bool.false_or]
  rw [Exp.failsP_of_hasFail pool (pxStripIR _ _) rfl, Bool.false_or]
  erw [pxvPre_env]
  erw [pxPre_fails]
  simp only [Exp.failsP, Exp.evalP, Bool.false_or, Env.get]
  exact pxvBody_fails pool ax y aw

end

end Mathri.Pow
