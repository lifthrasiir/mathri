/-
The FMA-free correctly rounded binary64 `cosh`, `sinh` and `tanh` as MathriIR programs: the fast
paths of `Mathri.Sinh.F64.CR.FastFn`, `SinhFastFn` and `TanhFn` on the kernel of the binary64 `exp`
without FMA (`Mathri.Exp.efnKer64IR`), with the changes of `Mathri.Sinh.F64.NoFma.Fn` (Dekker's
square for `lo`, `tanh`'s polynomial without FMA, the remainder by the split product), Ziv's tests
and the accurate paths (which have no FMA) unchanged.
-/
module

public import Mathri.Sinh.F64.NoFma.Fn
public import Mathri.Sinh.F64.CR.SinhFastSpec
public import Mathri.Sinh.F64.CR.TanhFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 Mathri.NoFma FloatLib.Floats
open Mathri.Atan (ArcAccData)

/-- `cosh`'s middle fast path without FMA on `a` on top of the context. -/
def nfChMidCRIR (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .unpack (efnKer64IR En)
  -- [na, sbp, flp, thp, a, …]
  (.let_ (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (efnKer64IR En)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.add64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.ite (.lt64 (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.sub64 (.var (.succ (.succ .zero))) (.sub64 (.var .zero) (.var (.succ .zero))))
      (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.var (.succ (.succ .zero))))))
  -- [l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.add64 (.var .zero) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- [ee, l, e, s, …]
  (.let_ (.mul64 (.var (.succ (.succ .zero))) (.f64 wE62))
  -- [lb, ee, l, e, s, …]
  (.let_ (.add64 (.var (.succ (.succ (.succ .zero)))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (acc _))
    (.var (.succ .zero)))))))))))))))

/-- The big fast path without FMA (`lo` by Dekker's square) on `a` on top of the context. -/
def nfChBigCRIR (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [h, a, …]
  .let_ (.mul64 (.var .zero) (.f64 wHalf64))
  -- [sb, fl, th, h, a, …]
  (.unpack (efnKer64IR En)
  -- [hi, sb, fl, th, …]
  (.let_ (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
  -- [lo, hi, sb, fl, th, …]
  (.let_ (nfDkCall (.var (.succ (.succ (.succ .zero)))) (.var .zero))
  -- [m, lo, hi, sb, fl, th, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ .zero)))) (.add64 (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero))))))
  -- [K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ (.shl (.shr (.var (.succ (.succ (.succ .zero)))) 12) 52)
  -- [t, K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero)))
  -- [ee, t, K, m, lo, hi, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 wE61))
  -- [lb, ee, t, K, m, lo, hi, …]
  (.let_ (.add64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, t, K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) (acc _))
    (.ofBits64 (.iadd (.iadd (.iadd (.bits64 (.var (.succ .zero))) (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ (.succ (.succ .zero)))))) (.word 0xfff0000000000000#64)))))))))))))

/-- `sinh`'s middle fast path without FMA on `a` on top of the context. -/
def nfShMidCRIR (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .unpack (efnKer64IR En)
  -- [na, sbp, flp, thp, a, …]
  (.let_ (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (efnKer64IR En)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.sub64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.sub64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))
  -- [l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.add64 (.var .zero) (.sub64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- [ee, l, e, s, N, P, …]
  (.let_ (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 wE61))
  -- [lb, ee, l, e, s, …]
  (.let_ (.add64 (.var (.succ (.succ (.succ .zero)))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (acc _))
    (.var (.succ .zero)))))))))))))))

/-- `tanh`'s polynomial fast path without FMA on `a` on top of the context. -/
def nfThPolyCRIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [z, a, …]
  .let_ (.mul64 (v# 0) (v# 0))
  -- [h3, z, a, …]
  (.let_ nfThH3IR
  -- [l, h3, z, a, …]
  (.let_ (.mul64 (v# 2) (.mul64 (v# 1) (v# 0)))
  -- [e, l, h3, z, a, …]
  (.let_ (.mul64 (v# 3) (.f64 wE56))
  -- [lb, e, l, h3, z, a, …]
  (.let_ (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, e, l, h3, z, a, …]
  (.let_ (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ (.bits64 (v# 6)) (acc _))
    (v# 1)))))))

/-- `tanh`'s exp fast path without FMA on `a` on top of the context. -/
def nfThExpCRIR (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [m, a, …]
  .let_ (.neg64 (.add64 (v# 0) (v# 0)))
  -- [sb, fl, th, m, a, …]
  (.unpack (efnKer64IR En)
  -- [q, sb, fl, th, …]
  (.let_ (scaleIR (.f64 wHalf64) (v# 0))
  -- [P, q, sb, fl, th, …]
  (.let_ (.mul64 (v# 3) (v# 0))
  -- [F, P, …]
  (.let_ (.mul64 (v# 3) (v# 1))
  -- [Ph, F, P, …]
  (.let_ (.add64 (v# 1) (v# 0))
  -- [Pl, Ph, F, P, …]
  (.let_ (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [nh, Pl, Ph, …]
  (.let_ (.sub64 (.f64 wHalf64) (v# 1))
  -- [dh, nh, Pl, Ph, …]
  (.let_ (.add64 (.f64 wHalf64) (v# 2))
  -- [nl, dh, nh, Pl, Ph, …]
  (.let_ (.sub64 (.sub64 (.sub64 (.f64 wHalf64) (v# 1)) (v# 3)) (v# 2))
  -- [dl, nl, dh, nh, Pl, Ph, …]
  (.let_ (.add64 (.sub64 (v# 4) (.sub64 (v# 1) (.f64 wHalf64))) (v# 3))
  -- [q0, dl, nl, dh, nh, …]
  (.let_ (.div64 (v# 3) (v# 2))
  -- [r, q0, dl, nl, dh, nh, …]
  (.let_ nfRemIR
  -- [l, r, q0, dl, nl, dh, nh, …]
  (.let_ (.div64 (.add64 (v# 0) (.sub64 (v# 3) (.mul64 (v# 1) (v# 2)))) (v# 4))
  -- [e, l, r, q0, …]
  (.let_ (.mul64 (v# 2) (.f64 wE56))
  -- [lb, e, l, r, q0, …]
  (.let_ (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, e, l, r, q0, dl, nl, dh, nh, Pl, Ph, F, P, q, sb, fl, th, m, a, …]
  (.let_ (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ (.bits64 (v# 18)) (acc _))
    (v# 1))))))))))))))))))

/-! ## Runs -/

private theorem nfChMidCRIR_eval (En : E64enWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (nfChMidCRIR En acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      chMidCRK (efnKer64 En) accF a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [nfChMidCRIR, chMidCRK, chZivWF, scaleIR, Exp.evalP, hk, hacc, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq]
  rfl

private theorem nfChBigCRIR_eval (En : E64enWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (nfChBigCRIR En acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      chBigCRK (efnKer64 En) dkE accF a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [nfChBigCRIR, chBigCRK, nfDkCall, nfDkIR, chZivWF, chScaleK, Exp.evalP, hk, hacc,
    Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]
  rfl

private theorem nfShMidCRIR_eval (En : E64enWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (nfShMidCRIR En acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      shMidCRK (efnKer64 En) accF a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [nfShMidCRIR, shMidCRK, zivEF, scaleIR, Exp.evalP, hk, hacc, Env.pushT,
    List.reverseAux, Env.get, decide_eq_true_eq]
  rfl

private theorem nfThPolyCRIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (nfThPolyCRIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      nfThPolyCRF accF a := by
  unfold AccIR at hacc
  simp only [nfThPolyCRIR, nfThPolyCRF, nfThH3IR, chZivF, Exp.evalP, hacc, Env.get,
    decide_eq_true_eq]
  rfl

private theorem nfThExpCRIR_eval (En : E64enWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (nfThExpCRIR En acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      thExpCRK (efnKer64 En) nfThDivCRF accF a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [nfThExpCRIR, thExpCRK, nfThDivCRF, thExpNDK, nfRemIR, hiIR, chZivF, scaleIR,
    Exp.evalP, hk, hacc, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]
  rfl

/-! ## The programs -/

/-- `cosh`'s `cr` without FMA. -/
def nfCoshCRFn64 (En : E64enWords) (I : ℕ) (D : A64Data) (name : String) : Fn1D :=
  ⟨name, coshCRIRG (nfChMidCRIR En (chAccCall I D)) (nfChBigCRIR En (chAccCall I D))⟩

theorem nfCoshCRFn64_run (En : E64enWords) (I : ℕ) (D : A64Data) (name : String) (x : Binary64) :
    (nfCoshCRFn64 En I D name).run x =
      coshCRG (chMidCRK (efnKer64 En) (chAccF I D)) (chBigCRK (efnKer64 En) dkE (chAccF I D)) x :=
  coshCRIRG_eval (fun a ρ => nfChMidCRIR_eval En (chAccCall_ir I D) a ρ)
    (fun a ρ => nfChBigCRIR_eval En (chAccCall_ir I D) a ρ) x

/-- `sinh`'s `cr` without FMA. -/
def nfSinhCRFn64 (En : E64enWords) (I : ℕ) (D : A64Data) (name : String) : Fn1D :=
  ⟨name, sinhCRIRG (shPolyCRIR shAccSCall) (nfShMidCRIR En (shAccBCall I D))
    (nfChBigCRIR En (shAccBCall I D))⟩

theorem nfSinhCRFn64_run (En : E64enWords) (I : ℕ) (D : A64Data) (name : String) (x : Binary64) :
    (nfSinhCRFn64 En I D name).run x =
      sinhCRG (shPolyCRF shAccSF) (shMidCRK (efnKer64 En) (shAccBF I D))
        (chBigCRK (efnKer64 En) dkE (shAccBF I D)) x :=
  sinhCRIRG_eval (fun a ρ => shPolyCRIR_eval shAccSCall_ir a ρ)
    (fun a ρ => nfShMidCRIR_eval En (shAccBCall_ir I D) a ρ)
    (fun a ρ => nfChBigCRIR_eval En (shAccBCall_ir I D) a ρ) x

/-- `tanh`'s `cr` without FMA. -/
def nfTanhCRFn64 (En : E64enWords) (I : ℕ) (EA : A64Data) (D : ArcAccData) (name : String) :
    Fn1D :=
  ⟨name, tanhIRG (nfThPolyCRIR (thAccCall I EA D)) (nfThExpCRIR En (thAccCall I EA D))⟩

theorem nfTanhCRFn64_run (En : E64enWords) (I : ℕ) (EA : A64Data) (D : ArcAccData) (name : String)
    (x : Binary64) :
    (nfTanhCRFn64 En I EA D name).run x =
      tanhG (nfThPolyCRF (thAccF I EA D)) (thExpCRK (efnKer64 En) nfThDivCRF (thAccF I EA D)) x :=
  tanhCRIRG_eval (fun a ρ => nfThPolyCRIR_eval (thAccCall_ir I EA D) a ρ)
    (fun a ρ => nfThExpCRIR_eval En (thAccCall_ir I EA D) a ρ) x

end Mathri.Sinh
