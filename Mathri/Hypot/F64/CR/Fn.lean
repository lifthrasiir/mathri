/-
The program of the correctly rounded binary64 `hypot` (`Mathri.Hypot.F64.CR.Spec`), with FMA or
without (`nf`): the cases inside the shell of `Mathri.Hypot.F64.Fn`, and its run (`crFn_run`).

The kernel (`Mathri.Hypot.F64.CR.KernelFn`) is inlined at its three uses; the subnormal path
`hypot_den` (`denK`) is a cold function.
-/
import Mathri.Hypot.F64.CR.KernelFn
import Mathri.Hypot.F64.CR.Spec

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats

/-- The subnormal path, of the parameters `[wM, wm]`. -/
def denIR : Exp [.u64, .u64] .f64 :=
  -- [wm, wM]; A: [A, wm, wM]
  .let_ (.cvt64 (.var (.succ .zero)))
  -- B: [B, A, wm, wM]
  (.let_ (.cvt64 (.var (.succ .zero)))
  -- th: [th, B, A, wm, wM]
  (.let_ (.sqrt64 (.add64 (.mul64 (.var (.succ .zero)) (.var (.succ .zero)))
      (.mul64 (.var .zero) (.var .zero))))
  -- k: [k, th, B, A, wm, wM]
  (.let_ (.ite (.lt64 (.var .zero) (.f64 w52.toNat))
      (.isub (.bits64 (.add64 (.var .zero) (.f64 w52.toNat))) (.word w52))
      (.isub (.bits64 (.var .zero)) (.word 0x4320000000000000#64)))
  -- N4: [N4, k, th, B, A, wm, wM]
  (.let_ (.iadd (.imul (.imul (.word 4#64) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.imul (.imul (.word 4#64) (.var (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.ite (.ult (.isub (.var .zero)
          (.imul (.iadd (.iadd (.var (.succ .zero)) (.var (.succ .zero))) (.word 1#64))
            (.iadd (.iadd (.var (.succ .zero)) (.var (.succ .zero))) (.word 1#64))))
        (.word 0x8000000000000000#64))
      (.ofBits64 (.iadd (.var (.succ .zero)) (.word 1#64)))
      (.ite (.ult (.isub (.var .zero)
            (.imul (.isub (.iadd (.var (.succ .zero)) (.var (.succ .zero))) (.word 1#64))
              (.isub (.iadd (.var (.succ .zero)) (.var (.succ .zero))) (.word 1#64))))
          (.word 0x8000000000000000#64))
        (.ofBits64 (.var (.succ .zero)))
        (.ofBits64 (.isub (.var (.succ .zero)) (.word 1#64)))))))))

/-- A call of the subnormal path. -/
def denCall {Γ : List Ty} (wM wm : Exp Γ .u64) : Exp Γ .f64 :=
  .call (ps := [.u64, .u64]) "hypot_den" .cold denIR (.tcons wM (.tcons wm .tnil))

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR (nf : Bool) : Exp KCtx .f64 :=
  -- c: [c, wy, wx, y, x]
  .let_ (.ult (.var (.succ .zero)) (.var .zero))
  -- wM: [wM, c, wy, wx, y, x]
  (.let_ (.ite (.var .zero) (.var (.succ .zero)) (.var (.succ (.succ .zero))))
  -- wm: [wm, wM, c, wy, wx, y, x]
  (.let_ (.ite (.var (.succ .zero)) (.var (.succ (.succ (.succ .zero))))
      (.var (.succ (.succ .zero))))
  -- X: [X, wm, wM, …]
  (.let_ (.ofBits64 (.var (.succ .zero)))
  -- Y: [Y, X, wm, wM, …]
  (.let_ (.ofBits64 (.var (.succ .zero)))
  -- fx: [fx, Y, X, wm, wM, …]
  (.let_ (.shr (.var (.succ (.succ (.succ .zero)))) 52)
    (.ite (.ult (.var (.succ (.succ (.succ .zero)))) (.word 1#64)) (.var (.succ (.succ .zero)))
      (.ite (.ult (.var (.succ (.succ (.succ (.succ .zero))))) (.word 0x10000000000000#64))
        (denCall (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ .zero)))))
        (.ite (.ult (.isub (.var .zero) (.shr (.var (.succ (.succ (.succ .zero)))) 52)) (.word 27#64))
          (.ite (.ult (.word 1423#64) (.var .zero))
            (.mul64 (hkCall nf (.mul64 (.var (.succ (.succ .zero))) (.f64 0x1A70000000000000))
                (.mul64 (.var (.succ .zero)) (.f64 0x1A70000000000000)))
              (.f64 0x6570000000000000))
            (.ite (.ult (.var .zero) (.word 623#64))
              -- Xs: [Xs, fx, Y, X, …]
              (.let_ (.mul64 (.var (.succ (.succ .zero))) (.f64 0x6570000000000000))
              -- Ys: [Ys, Xs, fx, Y, X, …]
              (.let_ (.mul64 (.var (.succ (.succ .zero))) (.f64 0x6570000000000000))
                (.ite (.ult (.isub (.shr (.bits64 (.var (.succ .zero))) 52)
                      (.shr (.bits64 (.var .zero)) 52)) (.word 27#64))
                  (.mul64 (hkCall nf (.var (.succ .zero)) (.var .zero)) (.f64 0x1A70000000000000))
                  (.var (.succ (.succ (.succ (.succ .zero))))))))
              (hkCall nf (.var (.succ (.succ .zero))) (.var (.succ .zero)))))
          (.var (.succ (.succ .zero)))))))))))

theorem denIR_eval (wM wm : BitVec 64) :
    denIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons wm (.cons wM .nil)) = denK wM wm := by
  simp only [denIR, denK, roundW, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem denCall_eval {Γ : List Ty} (wM wm : Exp Γ .u64) (ρ : Env Γ) :
    (denCall wM wm).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      denK (wM.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (wm.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [denCall, Exp.evalP, Env.pushT]
  exact denIR_eval _ _

theorem kerIR_eval (nf : Bool) (x y : Binary64) :
    (kerIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = crK nf x y := by
  simp only [kerIR, crK, crCore, up, dn, Exp.evalP, Env.get, decide_eq_true_eq, hkCall_eval,
    denCall_eval]
  by_cases hc : (wAbs x).toNat < (wAbs y).toNat
  · simp only [hc, ↓reduceIte]; rfl
  · simp only [hc, ↓reduceIte]; rfl

/-- The program, under the name `name`. -/
def crFn (nf : Bool) (name : String) : Fn2D := ⟨name, hShellIR (kerIR nf)⟩

theorem crFn_run (nf : Bool) (name : String) : (crFn nf name).run = hypotCR nf := by
  funext x y
  rw [Fn2D.run, show (crFn nf name).body = hShellIR (kerIR nf) from rfl]
  exact hShellIR_run (kerIR_eval nf) x y

theorem crFn_spec (nf : Bool) (name : String) : HypotSpec64CR (crFn nf name).run := by
  rw [crFn_run]; exact hypotCR_spec nf

end Mathri.Hypot.F64
