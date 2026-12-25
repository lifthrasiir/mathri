/-
The FMA-free binary64 `exp10` (`p0`): the program of `Mathri.Exp10.F64.Fn` around the kernel
without FMA, `e10nKer64` (`Mathri.Exp10.F64.NoFma.Kernel`), which keeps the bound of `e10Ker64`.
-/
module

public import Mathri.Exp10.F64.NoFma.Kernel
public import Mathri.Exp10.F64.Spec

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.NoFma FloatLib.Floats
open Mathri.Exp (wSH52)

/-- The kernel without FMA on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def e10nKer64IR (En : E10nWords) : Ker64IR := fun {_} =>
  -- s: [s, x]
  .note (.rem "Kernel for 10^x: s = 1.5*2^52 + k with k about x*4096*log2(10).") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 En.E.wInv)) (.f64 wSH52))
  -- kd: [kd, s, x]
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH52))
  -- zh = x - kd·L2H: [zh, kd, s, x]
  (.note (.rem "Cody-Waite reduction: z = x - k*log10(2)/4096.") <|
    .let_ "zh" (.sub64 (v# 2) (.mul64 (v# 0) (.f64 En.wL2H)))
  -- z = zh - kd·L2L: [z, zh, kd, s, x]
  (.let_ "z" (.sub64 (v# 0) (.mul64 (v# 1) (.f64 En.wL2L)))
  -- sb: [sb, z, zh, kd, s, x]
  (.note (.rem "T0[i0]*T1[i1] = th + tl is 2^(j/4096), the indices from the low bits of s.") <|
    .let_ "sb" (.bits64 (v# 3))
  -- t0h, t0l, t1h, t1l
  (.let_ "t0h" (tabIR En.E.W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR En.E.W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR En.E.W.T1h (v# 2))
  (.let_ "t1l" (tabIR En.E.W.T1l (v# 3))
  -- a0 = hi(t0h, 27): [t1l, t1h, t0l, t0h, sb, z, …]
  (.note (.rem "\nWithout FMA: split the high table words so that p = a0*b0 is exact,") <|
    .note (.rem "then th + tl is the product of the two table entries.") <|
    .let_ "a0" (hiIR (v# 3) 27)
  -- b0 = hi(t1h, 26)
  (.let_ "b0" (hiIR (v# 2) 26)
  -- p: [b0, a0, t1l, t1h, t0l, t0h, …]
  (.let_ "p" (.mul64 (v# 1) (v# 0))
  -- u: [p, b0, a0, t1l, t1h, t0l, t0h, …]
  (.let_ "u" (.add64 (.add64 (.mul64 (v# 2) (.sub64 (v# 4) (v# 1)))
        (.mul64 (.sub64 (v# 6) (v# 2)) (v# 4)))
      (.add64 (.mul64 (v# 6) (v# 3)) (.mul64 (v# 5) (v# 4))))
  -- th: [u, p, …]
  (.let_ "th" (.add64 (v# 1) (v# 0))
  -- tl: [th, u, p, …]
  (.let_ "tl" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- P: [tl, th, u, p, b0, a0, t1l, t1h, t0l, t0h, sb, z, …]
  (.note (.rem "P is about (10^z - 1)/z.") <|
    .let_ "P" (.add64 (.f64 En.E.wC1) (.mul64 (v# 11) (.add64 (.f64 En.E.wC2)
      (.mul64 (v# 11) (.add64 (.f64 En.E.wC3) (.mul64 (v# 11) (.f64 En.E.wC4)))))))
  -- w = z·P: [P, tl, th, …, sb, z, …]
  (.let_ "w" (.mul64 (v# 12) (v# 0))
  -- [w, P, tl, th, …, sb, …]
  (.note (.rem "Return (th, fl, sb): th + fl is about the value before scaling by 2^ie.") <|
    .tcons (v# 3)
    (.tcons (.add64 (.mul64 (v# 3) (v# 0)) (.add64 (v# 2) (.mul64 (v# 2) (v# 0))))
    (.tcons (v# 12) .tnil)))))))))))))))))))

theorem e10nKer64IR_Eval (En : E10nWords) : Ker64IR.Eval (e10nKer64IR En) (e10nKer64 En) := by
  intro pool Γ x ρ
  simp only [e10nKer64IR, hiIR, tabIR, Exp.evalP, Env.get]
  rfl

/-- `p0` without FMA. -/
def e10nFn64 (En : E10nWords) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHiT64 wLoT64 (e64MainIRG wSubT64 (e10nKer64IR En))⟩

/-- **`p0` without FMA is faithful.** -/
theorem e10nFn64_spec {En : E10nWords} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ} {N : ℕ}
    {l2ln : ℚ} (hI : E10Inst64 En.E inv M l2l c1 c2 c3 c4) (hN : E10nRedInst En N l2ln)
    (name : String) : Exp10Spec64 (e10nFn64 En name).run 0 := by
  rw [show (e10nFn64 En name).run = e64ShellG wHiT64 wLoT64 (e64MainG wSubT64 (e10nKer64 En)) from
    funext fun x => e64ShellIRG_eval wHiT64 wLoT64
      (fun x ax => e64MainIRG_eval wSubT64 (e10nKer64IR_Eval En) _ x ax) x]
  exact e10FG_spec fun _ hx hl hhi => e10nKer64_spec hI hN hx hl hhi

end Mathri.Exp10
