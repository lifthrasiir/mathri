/-
The FMA-free binary64 `exp` (`p0` and `cr`): the programs of `Mathri.Exp.F64.Fn` around the kernel
without FMA, `efnKer64` (`Mathri.Exp.F64.NoFma.Kernel`), which keeps the bound of `efKer64`.
-/
import Mathri.Exp.F64.NoFma.Kernel
import Mathri.Exp.F64.CR.Spec

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.NoFma FloatLib.Floats

/-- The kernel without FMA on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def efnKer64IR (En : E64enWords) : Ker64IR := fun {_} =>
  -- s: [s, x]
  .let_ (.add64 (.mul64 (.var .zero) (.f64 En.E.wInv)) (.f64 wSH52))
  -- kd: [kd, s, x]
  (.let_ (.sub64 (.var .zero) (.f64 wSH52))
  -- zh = x - kd·L2H: [zh, kd, s, x]
  (.let_ (.sub64 (.var (.succ (.succ .zero))) (.mul64 (.var .zero) (.f64 En.wL2H)))
  -- z = zh - kd·L2L: [z, zh, kd, s, x]
  (.let_ (.sub64 (.var .zero) (.mul64 (.var (.succ .zero)) (.f64 En.wL2L)))
  -- sb: [sb, z, zh, kd, s, x]
  (.let_ (.bits64 (.var (.succ (.succ (.succ .zero)))))
  -- t0h, t0l, t1h, t1l
  (.let_ (tabIR En.E.W.T0h (.shr (.var .zero) 6))
  (.let_ (tabIR En.E.W.T0l (.shr (.var (.succ .zero)) 6))
  (.let_ (tabIR En.E.W.T1h (.var (.succ (.succ .zero))))
  (.let_ (tabIR En.E.W.T1l (.var (.succ (.succ (.succ .zero)))))
  -- a0 = hi(t0h, 27): [t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ (hiIR (.var (.succ (.succ (.succ .zero)))) 27)
  -- b0 = hi(t1h, 26)
  (.let_ (hiIR (.var (.succ (.succ .zero))) 26)
  -- p: [b0, a0, t1l, t1h, t0l, t0h, …]
  (.let_ (.mul64 (.var (.succ .zero)) (.var .zero))
  -- u: [p, b0, a0, t1l, t1h, t0l, t0h, …]
  (.let_ (.add64 (.add64 (.mul64 (.var (.succ (.succ .zero))) (.sub64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
        (.mul64 (.sub64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ .zero)))))))
      (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ (.succ .zero))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- th: [u, p, …]
  (.let_ (.add64 (.var (.succ .zero)) (.var .zero))
  -- tl: [th, u, p, …]
  (.let_ (.add64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))
  -- q: [tl, th, u, p, b0, a0, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.add64 (.f64 En.E.wC2)
      (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.add64 (.f64 En.E.wC3) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.f64 En.E.wC4))))))
  -- tz: [q, tl, th, …, sb, z, …]
  (.let_ (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
  -- [tz, q, tl, th, …, sb, …]
  (.tcons (.var (.succ (.succ (.succ .zero))))
    (.tcons (.add64 (.add64 (.var .zero) (.mul64 (.var .zero) (.var (.succ .zero)))) (.var (.succ (.succ .zero))))
    (.tcons (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))) .tnil)))))))))))))))))))

theorem efnKer64IR_Eval (En : E64enWords) : Ker64IR.Eval (efnKer64IR En) (efnKer64 En) := by
  intro pool Γ x ρ
  simp only [efnKer64IR, hiIR, tabIR, Exp.evalP, Env.get]
  rfl

/-- `p0` without FMA. -/
def efnFn64 (En : E64enWords) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHiE64 wLoE64 (e64MainIRG wSubE64 (efnKer64IR En))⟩

/-- **`p0` without FMA is faithful.** -/
theorem efnFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) (name : String) :
    ExpSpec64 (efnFn64 En name).run 0 := by
  rw [show (efnFn64 En name).run = e64ShellG wHiE64 wLoE64 (e64MainG wSubE64 (efnKer64 En)) from
    funext fun x => e64ShellIRG_eval wHiE64 wLoE64
      (fun x ax => e64MainIRG_eval wSubE64 (efnKer64IR_Eval En) _ x ax) x]
  exact efFG_spec fun _ hx hl hhi => efnKer64_spec hI hN hx hl hhi

/-- `cr` without FMA. -/
def efnCRFn64 (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1D :=
  ⟨name, e64ShellIRG wHiE64 wLoE64 (e64CRMainIRG wSubE64 (efnKer64IR En) acc)⟩

/-- **`cr` without FMA is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem efnCRFn64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR acc accF) (hA : ExpAccSpec64 accF) (name : String) :
    ExpSpec64CR (efnCRFn64 En acc name).run := by
  rw [show (efnCRFn64 En acc name).run =
      e64ShellG wHiE64 wLoE64 (e64CRMainG wSubE64 (efnKer64 En) accF) from
    funext fun x => e64ShellIRG_eval wHiE64 wLoE64
      (fun x ax => e64CRMainIRG_eval wSubE64 (efnKer64IR_Eval En) hacc x ax) x]
  exact efCRFG_spec (fun _ hx hl hhi => efnKer64_spec hI hN hx hl hhi) hA

end Mathri.Exp
