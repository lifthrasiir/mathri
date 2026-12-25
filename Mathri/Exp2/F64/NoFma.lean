/-
The FMA-free binary64 `exp2` (`p0` and `cr`): the programs of `Mathri.Exp2.F64.Fn` around the
kernel without FMA, `e64nKer` (`Mathri.Exp2.F64.NoFma.Kernel`), which keeps the bound of `e64Ker`.
-/
module

public import Mathri.Exp2.F64.NoFma.Kernel
public import Mathri.Exp2.F64.CR.Spec

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 Mathri.NoFma FloatLib.Floats

/-- The kernel without FMA on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def e64nKerIR (W : E64Words) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  -- s
  .note (.rem "exp2 kernel without FMA: 2^x = 2^ie * (th + fl). SH = 1.5 * 2^40, so s - SH") <|
  .note (.rem "is x rounded to a multiple of 2^-12") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH64))
  -- z: [s, x]
  (.note (.rem "z = x - (s - SH), the rest, |z| <= 2^-13, exact") <|
    .let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH64)))
  -- sb: [z, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- t0h, t0l, t1h, t1l: [sb, z, s, x]
  (.note (.rem "\nDouble-double table entries of 2^(j/64) and of 2^(j/4096), j from the low") <|
  .note (.rem "bits of s") <|
    .let_ "t0h" (tabIR W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR W.T1h (v# 2))
  (.let_ "t1l" (tabIR W.T1l (v# 3))
  -- a0 = hi(t0h, 27): [t1l, t1h, t0l, t0h, sb, z, s, x]
  (.note (.rem "\nTable product without FMA: split each high word; p = a0 * b0 is exact") <|
    .let_ "a0" (hiIR (v# 3) 27)
  -- b0 = hi(t1h, 26): [a0, t1l, t1h, t0l, t0h, ...]
  (.let_ "b0" (hiIR (v# 2) 26)
  -- p: [b0, a0, t1l, t1h, t0l, t0h, ...]
  (.let_ "p" (.mul64 (v# 1) (v# 0))
  -- u: [p, b0, a0, t1l, t1h, t0l, t0h, ...]
  (.note (.rem "u = the rest of (t0h + t0l) * (t1h + t1l) - p") <|
    .let_ "u" (.add64 (.add64 (.mul64 (v# 2) (.sub64 (v# 4) (v# 1)))
        (.mul64 (.sub64 (v# 6) (v# 2)) (v# 4)))
      (.add64 (.mul64 (v# 6) (v# 3)) (.mul64 (v# 5) (v# 4))))
  -- th: [u, p, b0, a0, t1l, t1h, t0l, t0h, ...]
  (.note (.rem "th + tl = p + u (Fast2Sum)") <|
    .let_ "th" (.add64 (v# 1) (v# 0))
  -- tl: [th, u, p, b0, a0, t1l, t1h, t0l, t0h, sb, z, s, x]
  (.let_ "tl" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- P: [tl, th, u, p, b0, a0, t1l, t1h, t0l, t0h, sb, z, s, x]
  (.note (.rem "\nP ~ (2^z - 1) / z; the result is (th, th * z * P + tl, sb)") <|
    .let_ "P" (.add64 (.f64 W.wC1)
      (.add64 (.mul64 (v# 11) (.f64 W.wC2))
        (.mul64 (.mul64 (v# 11) (v# 11))
          (.add64 (.f64 W.wC3) (.mul64 (v# 11) (.f64 W.wC4))))))
  (.tcons (v# 2)
    (.tcons (.add64 (.mul64 (.mul64 (v# 2) (v# 12)) (v# 0)) (v# 1))
    (.tcons (v# 11) .tnil))))))))))))))))

theorem e64nKerIR_Eval (W : E64Words) : Ker64IR.Eval (e64nKerIR W) (e64nKer W) := by
  intro pool Γ x ρ
  simp only [e64nKerIR, hiIR, tabIR, Exp.evalP, Env.get]
  rfl

/-- `p0` without FMA. -/
def e64nFn (W : E64Words) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHi64 wLo64 (e64MainIRG wSub64 (e64nKerIR W)) true⟩

/-- **`p0` without FMA is faithful.** -/
theorem e64nFn_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) (name : String) :
    Exp2Spec64 (e64nFn W name).run 0 := by
  rw [show (e64nFn W name).run = e64Shell (e64MainG wSub64 (e64nKer W)) from funext fun x =>
    e64ShellIRG_eval wHi64 wLo64
      (fun x ax => e64MainIRG_eval wSub64 (e64nKerIR_Eval W) _ x ax) x]
  exact e64FG_spec fun _ hx hlo hhi _ => e64nKer_ok hI hx hlo hhi

/-- `cr` without FMA. -/
def e64nCRFn (W : E64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHi64 wLo64 (e64CRMainIRG wSub64 (e64nKerIR W) acc) true⟩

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
