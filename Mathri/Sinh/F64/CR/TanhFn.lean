/-
The correctly rounded binary64 `tanh` as a MathriIR program, and its Lean model: the shell of `p0`
(`Mathri.Sinh.tanhG`, `tanhIRG`) around the fast paths with Ziv's test,

    ax < 0x3e40000000000000 (|x| < 2^-27)  → x
    ax < 0x3fc0000000000000 (a < 1/8)      → ±(the polynomial fast path on a)   (`thPolyCRF`)
    ax < 0x40330fc1931f09ca                → ±(the exp fast path on a)          (`thExpCRF`)
    ax ≤ 0x7ff0000000000000                → ±1
    otherwise                              → NaN

and the accurate path (`thAccCall`, the cold C function `tanh_accurate`), which the polynomial path
calls on the word of `a`, the exp path on the word of `-2a = -(a + a)`.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.CR.TanhFastPoly
public import Mathri.Sinh.F64.CR.TanhFastExp
public import Mathri.Sinh.F64.CR.TanhLinAcc
import Mathri.Sinh.F64.TanhFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)
open Mathri.Atan (ArcAccData)

/-- The polynomial fast path on `a` on top of the context. -/
def thPolyCRIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [z, a, …]
  .note (.rem "tanh by polynomial, a < 1/8: tanh a ~ a + a z h3(z), z = a^2 (terms up to a^15)") <|
  .let_ "z" (.mul64 (v# 0) (v# 0))
  -- [h3, z, a, …]
  (.let_ "h3" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0)
      (.fma64 (v# 0) (.f64 wTC15) (.f64 wTC13)) (.f64 wTC11)) (.f64 wTC9)) (.f64 wTC7))
      (.f64 wTC5)) (.f64 wTC3))
  -- [l, h3, z, a, …]
  (.let_ "l" (.mul64 (v# 2) (.mul64 (v# 1) (v# 0)))
  -- [e, l, h3, z, a, …]
  (.note (.rem "Ziv test on a + l, error bound e") <|
  .let_ "e" (.mul64 (v# 0) (.f64 wEM11))
  -- [lb, e, l, h3, z, a, …]
  (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, e, l, h3, z, a, …]
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "w" (.bits64 (v# 6)) (acc _))
    (v# 1)))))))

/-- The exp fast path on `a` on top of the context. -/
def thExpCRIR (E : E64eWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [m, a, …]
  .note (.rem "tanh a = (1/2 - e^-2a / 2) / (1/2 + e^-2a / 2); exp kernel on -2a") <|
  .let_ "m" (.neg64 (.add64 (v# 0) (v# 0)))
  -- [sb, fl, th, m, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efKer64FIR E)
  -- [q, sb, fl, th, …]
  (.note (.rem "q = 2^(ie-1); (P, F) = (th q, fl q) is e^-2a / 2, then Ph + Pl (Fast2Sum)") <|
  .let_ "q" (scaleIR (.f64 wHalf64) (v# 0))
  -- [P, q, sb, fl, th, …]
  (.let_ "P" (.mul64 (v# 3) (v# 0))
  -- [F, P, …]
  (.let_ "F" (.mul64 (v# 3) (v# 1))
  -- [Ph, F, P, …]
  (.let_ "Ph" (.add64 (v# 1) (v# 0))
  -- [Pl, Ph, F, P, …]
  (.let_ "Pl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [nh, Pl, Ph, …]
  (.note (.rem "numerator nh + nl = 1/2 - (Ph + Pl), denominator dh + dl = 1/2 + (Ph + Pl)") <|
  .let_ "nh" (.sub64 (.f64 wHalf64) (v# 1))
  -- [dh, nh, Pl, Ph, …]
  (.let_ "dh" (.add64 (.f64 wHalf64) (v# 2))
  -- [nl, dh, nh, Pl, Ph, …]
  (.let_ "nl" (.sub64 (.sub64 (.sub64 (.f64 wHalf64) (v# 1)) (v# 3)) (v# 2))
  -- [dl, nl, dh, nh, Pl, Ph, …]
  (.let_ "dl" (.add64 (.sub64 (v# 4) (.sub64 (v# 1) (.f64 wHalf64))) (v# 3))
  -- [inv, dl, nl, dh, nh, …]
  (.note (.rem "quotient q0 = nh inv, inv = 1/dh; correction ql from the remainder (FMA)") <|
  .let_ "inv" (.div64 (.f64 wOne64) (v# 2))
  -- [q0, inv, dl, nl, dh, nh, …]
  (.let_ "q0" (.mul64 (v# 4) (v# 0))
  -- [ql, q0, inv, dl, nl, dh, nh, …]
  (.let_ "ql" (.mul64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 4) (v# 5))
      (.fma64 (.neg64 (v# 0)) (v# 2) (v# 3))) (v# 1))
  -- [lb, ql, q0, inv, …]
  (.note (.rem "Ziv test on q0 + ql, fixed error bound") <|
  .let_ "lb" (.add64 (v# 1) (.sub64 (v# 0) (.f64 wE64)))
  -- [ub, lb, ql, q0, inv, dl, nl, dh, nh, Pl, Ph, F, P, q, sb, fl, th, m, a, …]
  (.let_ "ub" (.add64 (v# 2) (.add64 (v# 1) (.f64 wE64)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "w" (.bits64 (v# 17)) (acc _))
    (v# 1)))))))))))))))))

private theorem thPolyCRIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (thPolyCRIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = thPolyCRF accF a := by
  unfold AccIR at hacc
  simp only [thPolyCRIR, thPolyCRF, zivEF, Exp.evalP, hacc, Env.get, decide_eq_true_eq]
  rfl

private theorem thExpCRIR_eval (E : E64eWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (thExpCRIR E acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = thExpCRF E accF a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [thExpCRIR, thExpCRF, thDivCRF, thExpND, zivEF, scaleIR, Exp.evalP, hk, hacc, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq]
  rfl

set_option maxRecDepth 10000 in
theorem tanhCRIRG_eval {poly ex : Exp [.f64, .u64, .u64, .f64] .f64} {polyF exF : Binary64 → Binary64}
    (hp : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      poly.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = polyF a)
    (he : ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      ex.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = exF a) (x : Binary64) :
    (tanhIRG poly ex).eval (.cons x .nil) = tanhG polyF exF x := by
  unfold tanhIRG tanhG Exp.eval
  simp only [Exp.evalP, Env.get, thSgnIR, decide_eq_true_eq, hp, he]
  simp only [BitVec.toNat_ofNat, show wPolyTh64 % 2 ^ 64 = wPolyTh64 by decide,
    show wTinyTh64 % 2 ^ 64 = wTinyTh64 by decide, show wOneTh64 % 2 ^ 64 = wOneTh64 by decide]
  rfl

/-- `cr`. -/
def tanhCRFn64 (E : E64eWords) (I : ℕ) (EA : A64Data) (D : ArcAccData) (name : String) : Fn1D :=
  ⟨name, tanhIRG (thPolyCRIR (thAccCall I EA D)) (thExpCRIR E (thAccCall I EA D))⟩

theorem tanhCRFn64_run (E : E64eWords) (I : ℕ) (EA : A64Data) (D : ArcAccData) (name : String)
    (x : Binary64) :
    (tanhCRFn64 E I EA D name).run x =
      tanhG (thPolyCRF (thAccF I EA D)) (thExpCRF E (thAccF I EA D)) x :=
  tanhCRIRG_eval (fun a ρ => thPolyCRIR_eval (thAccCall_ir I EA D) a ρ)
    (fun a ρ => thExpCRIR_eval E (thAccCall_ir I EA D) a ρ) x

end Mathri.Sinh
