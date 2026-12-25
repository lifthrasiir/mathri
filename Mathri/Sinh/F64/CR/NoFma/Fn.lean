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
  .note (.rem "Middle path (|x| < 26): cosh a = (e^a + e^-a) / 2 from two exp kernels.") <|
  .unpack (names := ["thp", "flp", "sbp"]) (efnKer64IR En)
  -- [na, sbp, flp, thp, a, …]
  (.let_ "na" (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) (efnKer64IR En)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "q = 2^(ie-1), by the exponent; P = thp qp and N = thn qn are exact") <|
  .let_ "qp" (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "P" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "N" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "s + l ~ cosh a: s + e = P + N (Fast2Sum), l adds the low parts") <|
  .let_ "s" (.add64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.ite (.lt64 (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.sub64 (.var (.succ (.succ .zero))) (.sub64 (.var .zero) (.var (.succ .zero))))
      (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.var (.succ (.succ .zero))))))
  -- [l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "l" (.add64 (.var .zero) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- [ee, l, e, s, …]
  (.note (.rem "Ziv test, error bound ee = s 2^-62: done if both ends round alike") <|
  .let_ "ee" (.mul64 (.var (.succ (.succ .zero))) (.f64 wE62))
  -- [lb, ee, l, e, s, …]
  (.let_ "lb" (.add64 (.var (.succ (.succ (.succ .zero)))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "ub" (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ "w" (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (acc _))
    (.var (.succ .zero)))))))))))))))

/-- The big fast path without FMA (`lo` by Dekker's square) on `a` on top of the context. -/
def nfChBigCRIR (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [h, a, …]
  .note (.rem "Big path (a >= 26): e^-a is negligible; cosh a ~ (e^(a/2))^2 / 2.") <|
  .let_ "h" (.mul64 (.var .zero) (.f64 wHalf64))
  -- [sb, fl, th, h, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efnKer64IR En)
  -- [hi, sb, fl, th, …]
  (.note (.rem "(th + fl)^2 = hi + lo + m: hi + lo = th^2 exactly (Dekker product, no FMA)") <|
  .let_ "hi" (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
  -- [lo, hi, sb, fl, th, …]
  (.let_ "lo" (nfDkCall (.var (.succ (.succ (.succ .zero)))) (.var .zero))
  -- [m, lo, hi, sb, fl, th, …]
  (.let_ "m" (.mul64 (.var (.succ (.succ (.succ .zero)))) (.add64 (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero))))))
  -- [K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ "K" (.shl (.shr (.var (.succ (.succ (.succ .zero)))) 12) 52)
  -- [t, K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ "t" (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero)))
  -- [ee, t, K, m, lo, hi, …]
  (.note (.rem "Ziv test, error bound ee = hi 2^-61; then scale by 2^(2 ie - 1)") <|
  .let_ "ee" (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 wE61))
  -- [lb, ee, t, K, m, lo, hi, …]
  (.let_ "lb" (.add64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, t, K, m, lo, hi, sb, fl, th, h, a, …]
  (.let_ "ub" (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ "w" (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) (acc _))
    (.ofBits64 (.iadd (.iadd (.iadd (.bits64 (.var (.succ .zero))) (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ (.succ (.succ .zero)))))) (.word 0xfff0000000000000#64)))))))))))))

/-- `sinh`'s middle fast path without FMA on `a` on top of the context. -/
def nfShMidCRIR (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "Middle sinh path: sinh a = (e^a - e^-a) / 2 from two exp kernels.") <|
  .unpack (names := ["thp", "flp", "sbp"]) (efnKer64IR En)
  -- [na, sbp, flp, thp, a, …]
  (.let_ "na" (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) (efnKer64IR En)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "q = 2^(ie-1), by the exponent; P = thp qp and N = thn qn are exact") <|
  .let_ "qp" (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "P" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "N" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "s + l ~ sinh a: s + e = P - N (Fast2Sum), l adds the low parts") <|
  .let_ "s" (.sub64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.sub64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))
  -- [l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "l" (.add64 (.var .zero) (.sub64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero))))))))
  -- [ee, l, e, s, N, P, …]
  (.note (.rem "Ziv test, error bound ee = P 2^-61: done if both ends round alike") <|
  .let_ "ee" (.mul64 (.var (.succ (.succ (.succ (.succ .zero))))) (.f64 wE61))
  -- [lb, ee, l, e, s, …]
  (.let_ "lb" (.add64 (.var (.succ (.succ (.succ .zero)))) (.sub64 (.var (.succ .zero)) (.var .zero)))
  -- [ub, lb, ee, l, e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "ub" (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (.var (.succ .zero))) (.bits64 (.var .zero))))
    (.let_ "w" (.bits64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))
      (acc _))
    (.var (.succ .zero)))))))))))))))

/-- `tanh`'s polynomial fast path without FMA on `a` on top of the context. -/
def nfThPolyCRIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [z, a, …]
  .note (.rem "tanh by polynomial, a small: tanh a ~ a + a z h3(z), z = a^2.") <|
  .let_ "z" (.mul64 (v# 0) (v# 0))
  -- [h3, z, a, …]
  (.let_ "h3" nfThH3IR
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

/-- `tanh`'s exp fast path without FMA on `a` on top of the context. -/
def nfThExpCRIR (En : E64enWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  -- [m, a, …]
  .note (.rem "tanh a = (1/2 - e^-2a / 2) / (1/2 + e^-2a / 2); exp kernel on -2a") <|
  .let_ "m" (.neg64 (.add64 (v# 0) (v# 0)))
  -- [sb, fl, th, m, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efnKer64IR En)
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
  -- [q0, dl, nl, dh, nh, …]
  (.note (.rem "quotient q0 = nh/dh; remainder r (split product, no FMA), correction l") <|
  .let_ "q0" (.div64 (v# 3) (v# 2))
  -- [r, q0, dl, nl, dh, nh, …]
  (.let_ "r" nfRemIR
  -- [l, r, q0, dl, nl, dh, nh, …]
  (.let_ "l" (.div64 (.add64 (v# 0) (.sub64 (v# 3) (.mul64 (v# 1) (v# 2)))) (v# 4))
  -- [lb, l, r, q0, …]
  (.note (.rem "Ziv test on q0 + l, fixed error bound") <|
  .let_ "lb" (.add64 (v# 2) (.sub64 (v# 0) (.f64 wE63)))
  -- [ub, lb, l, r, q0, dl, nl, dh, nh, Pl, Ph, F, P, q, sb, fl, th, m, a, …]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 1) (.f64 wE63)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "w" (.bits64 (v# 17)) (acc _))
    (v# 1)))))))))))))))))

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
  simp only [nfThPolyCRIR, nfThPolyCRF, nfThH3IR, zivEF, Exp.evalP, hacc, Env.get,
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
  simp only [nfThExpCRIR, thExpCRK, nfThDivCRF, thExpNDK, nfRemIR, hiIR, zivEF, scaleIR,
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
