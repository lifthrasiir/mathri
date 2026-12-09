/-
The FMA-free binary64 `exp2` (`p0` and `cr`): the programs of `Mathri.Exp2.F64.Fn` around the
kernel without FMA, `e64nKer` (`Mathri.Exp2.F64.NoFma.Kernel`), which keeps the bound of `e64Ker`.
-/
import Mathri.Exp2.F64.NoFma.Kernel
import Mathri.Exp2.F64.CR.Spec

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats

/-- The kernel without FMA on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def e64nKerIR (W : E64Words) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  -- s
  .let_ (.add64 (.var .zero) (.f64 wSH64))
  -- z: [s, x]
  (.let_ (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.f64 wSH64)))
  -- sb: [z, s, x]
  (.let_ (.bits64 (.var (.succ .zero)))
  -- t0h, t0l, t1h, t1l: [sb, z, s, x]
  (.let_ (tabIR W.T0h (.shr (.var .zero) 6))
  (.let_ (tabIR W.T0l (.shr (.var (.succ .zero)) 6))
  (.let_ (tabIR W.T1h (.var (.succ (.succ .zero))))
  (.let_ (tabIR W.T1l (.var (.succ (.succ (.succ .zero)))))
  -- a0 = hi(t0h, 27): [t1l, t1h, t0l, t0h, sb, z, s, x]
  (.let_ (hiIR (.var (.succ (.succ (.succ .zero)))) 27)
  -- b0 = hi(t1h, 26): [a0, t1l, t1h, t0l, t0h, ...]
  (.let_ (hiIR (.var (.succ (.succ .zero))) 26)
  -- p: [b0, a0, t1l, t1h, t0l, t0h, ...]
  (.let_ (.mul64 (.var (.succ .zero)) (.var .zero))
  -- u: [p, b0, a0, t1l, t1h, t0l, t0h, ...]
  (.let_ (.add64 (.add64 (.mul64 (.var (.succ (.succ .zero))) (.sub64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
        (.mul64 (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ .zero)))))))
      (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ (.succ .zero))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- th: [u, p, b0, a0, t1l, t1h, t0l, t0h, ...]
  (.let_ (.add64 (.var (.succ .zero)) (.var .zero))
  -- tl: [th, u, p, b0, a0, t1l, t1h, t0l, t0h, sb, z, s, x]
  (.let_ (.add64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))
  -- P: [tl, th, u, p, b0, a0, t1l, t1h, t0l, t0h, sb, z, s, x]
  (.let_ (.add64 (.f64 W.wC1)
      (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.f64 W.wC2))
        (.mul64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
          (.add64 (.f64 W.wC3) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.f64 W.wC4))))))
  (.tcons (.var (.succ (.succ .zero)))
    (.tcons (.add64 (.mul64 (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) (.var .zero)) (.var (.succ .zero)))
    (.tcons (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) .tnil))))))))))))))))

theorem e64nKerIR_Eval (W : E64Words) : Ker64IR.Eval (e64nKerIR W) (e64nKer W) := by
  intro pool Γ x ρ
  simp only [e64nKerIR, hiIR, tabIR, Exp.evalP, Env.get]
  rfl

/-- `p0` without FMA. -/
def e64nFn (W : E64Words) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHi64 wLo64 (e64MainIRG wSub64 (e64nKerIR W))⟩

/-- **`p0` without FMA is faithful.** -/
theorem e64nFn_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) (name : String) :
    Exp2Spec64 (e64nFn W name).run 0 := by
  rw [show (e64nFn W name).run = e64Shell (e64MainG wSub64 (e64nKer W)) from funext fun x =>
    e64ShellIRG_eval wHi64 wLo64
      (fun x ax => e64MainIRG_eval wSub64 (e64nKerIR_Eval W) _ x ax) x]
  exact e64FG_spec fun _ hx hlo hhi _ => e64nKer_ok hI hx hlo hhi

/-- `cr` without FMA. -/
def e64nCRFn (W : E64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHi64 wLo64 (e64CRMainIRG wSub64 (e64nKerIR W) acc)⟩

/-- **`cr` without FMA is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem e64nCRFn_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR acc accF) (hA : E64AccSpec accF) (name : String) :
    Exp2Spec64CR (e64nCRFn W acc name).run := by
  rw [show (e64nCRFn W acc name).run = e64Shell (e64CRMainG wSub64 (e64nKer W) accF) from
    funext fun x => e64ShellIRG_eval wHi64 wLo64
      (fun x ax => e64CRMainIRG_eval wSub64 (e64nKerIR_Eval W) hacc x ax) x]
  exact e64CRFG_spec (fun _ hx hlo hhi _ => e64nKer_ok hI hx hlo hhi) hA

end Mathri.Exp2
