/-
The FMA-free binary64 `cosh`, `sinh` and `tanh` (`p0`) as MathriIR programs, on the kernel of the
binary64 `exp` without FMA (`Mathri.Exp.efnKer64IR`): the programs of `Mathri.Sinh.F64.Fn`,
`SinhFn` and `TanhFn` with

* `lo = th² - RN(th²)` of the big path by Dekker's square (`Mathri.F64.dkE`, `nfDkCall`);
* `tanh`'s polynomial by Horner's scheme with each `fma(z, h, c)` as `z·h + c`, and
  `y = a + a·(z·h)` (`Mathri.Sinh.nfThPolyF`);
* `tanh`'s remainder `r = nh - q0·dh` by the split product (`Mathri.Sinh.nfRem`).

Each program runs the models of the paths around any kernel (`chMidK`, `chBigK`, `shMidK`,
`thExpK`) on `efnKer64` (`nfCoshFn64_run`, `nfSinhFn64_run`, `nfTanhFn64_run`).
-/
module

public import Mathri.Sinh.F64.NoFma.Div
public import Mathri.Sinh.F64.NoFma.Poly
public import Mathri.Sinh.F64.SinhFn
public import Mathri.Exp.F64.NoFma
public import Mathri.F64.Dekker

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 Mathri.NoFma FloatLib.Floats

/-- Dekker's square of `a`, given `p = a·a`, in a context `[p, a, …]`: `dkE a`. -/
def nfDkIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- ah: [ah, p, a]
  .note (.rem "Dekker's square: split a into ah (26 bits) + al, return the rounding error lo =") <|
  .note (.rem "a*a - p of p = a*a without FMA.") <|
  .let_ "ah" (.ofBits64 (.shl (.shr (.iadd (.bits64 (v# 1)) (.word 0x4000000#64)) 27) 27))
  -- al: [al, ah, p, a]
  (.let_ "al" (.sub64 (v# 2) (v# 0))
    (.add64 (.add64 (.sub64 (.mul64 (v# 1) (v# 1)) (v# 2)) (.mul64 (.add64 (v# 1) (v# 1)) (v# 0)))
      (.mul64 (v# 0) (v# 0))))

/-- `nfDkIR` at `a`, `p`, inline. -/
def nfDkCall {Γ : List Ty} (a p : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["a", "p"]) (.tcons a (.tcons p .tnil)) nfDkIR

/-- The remainder `nh - q0·dh` without FMA (`nfRem`), in a context `[q0, dl, nl, dh, nh, …]`. -/
def nfRemIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  -- qh: [qh, q0, dl, nl, dh, nh, …]
  .note (.rem "Remainder r = nh + nl - q0*(dh + dl) without FMA (without nl): split q0 and dh") <|
  .note (.rem "into high and low halves so the partial products are exact.") <|
  .let_ "qh" (hiIR (v# 0) 27)
  -- dhh: [dhh, qh, q0, dl, nl, dh, nh, …]
  (.let_ "dhh" (hiIR (v# 4) 26)
    (.sub64 (.sub64 (v# 6) (.mul64 (v# 1) (v# 0)))
      (.add64 (.mul64 (v# 1) (.sub64 (v# 5) (v# 0))) (.mul64 (.sub64 (v# 2) (v# 1)) (v# 5)))))

/-- `h₃` of `tanh`'s polynomial without FMA, on `z` on top of the context. -/
def nfThH3IR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0)
      (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.f64 wTC15)) (.f64 wTC13))) (.f64 wTC11)))
      (.f64 wTC9))) (.f64 wTC7))) (.f64 wTC5))) (.f64 wTC3))

/-- `tanh`'s polynomial path without FMA on `a` on top of the context. -/
def nfThPolyIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [z, a, …]
  .note (.rem "a < 1/8: tanh a = a + a*z*h(z), z = a*a, Horner's scheme without FMA.") <|
  .let_ "z" (.mul64 (v# 0) (v# 0))
  (.add64 (v# 1) (.mul64 (v# 1) (.mul64 (v# 0) nfThH3IR)))

/-- `cosh`'s middle path without FMA on `a` on top of the context. -/
def nfChMidIR (En : E64enWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "cosh a = (e^a + e^-a)/2 for moderate a. The exp kernel without FMA returns (thp,") <|
  .note (.rem "flp, sbp) for a: thp + flp the mantissa of e^a, sbp holding its exponent.") <|
  .unpack (names := ["thp", "flp", "sbp"]) (efnKer64IR En)
  -- [na, sbp, flp, thp, a, …]
  (.note (.rem "\nThe same kernel at -a.") <|
   .let_ "na" (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) (efnKer64IR En)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "qp, qn: half of the two powers of two, so P = thp*qp and N = thn*qn are exact.") <|
   .let_ "qp" (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "P" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "N" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "s = P + N and e its error (Fast2Sum, larger term first); then add the low") <|
   .note (.rem "parts.") <|
   .let_ "s" (.add64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.ite (.lt64 (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.sub64 (.var (.succ (.succ .zero))) (.sub64 (.var .zero) (.var (.succ .zero))))
      (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.var (.succ (.succ .zero))))))
  (.add64 (.var (.succ .zero)) (.add64 (.var .zero) (.add64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero)))))))))))))))))

/-- The big path without FMA (`lo` by Dekker's square) on `a` on top of the context. -/
def nfChBigIR (En : E64enWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [h, a, …]
  .note (.rem "Large a: e^a/2 = (e^(a/2))^2/2. The kernel at h = a/2 gives th + fl and its") <|
  .note (.rem "exponent.") <|
  .let_ "h" (.mul64 (.var .zero) (.f64 wHalf64))
  -- [sb, fl, th, h, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efnKer64IR En)
  -- [hi, sb, fl, th, …]
  (.note (.rem "\n(th + fl)^2 = hi + lo + m, with lo the rounding error of th*th (Dekker's") <|
   .note (.rem "square).") <|
   .let_ "hi" (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
  -- [lo, hi, sb, fl, th, …]
  (.let_ "lo" (nfDkCall (.var (.succ (.succ (.succ .zero)))) (.var .zero))
  -- [m, lo, hi, sb, fl, th, …]
  (.let_ "m" (.mul64 (.var (.succ (.succ (.succ .zero)))) (.add64 (.add64 (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero))))))
  -- [K, m, lo, hi, sb, fl, th, …]
  (.note (.rem "Add twice the exponent K (the square), minus 1 (the halving), into the exponent") <|
   .note (.rem "field.") <|
   .let_ "K" (.shl (.shr (.var (.succ (.succ (.succ .zero)))) 12) 52)
  (.ofBits64 (.iadd (.iadd (.iadd (.bits64 (.add64 (.var (.succ (.succ (.succ .zero)))) (.add64 (.var (.succ (.succ .zero))) (.var (.succ .zero))))) (.var .zero)) (.var .zero))
    (.word 0xfff0000000000000#64))))))))

/-- `sinh`'s middle path without FMA on `a` on top of the context. -/
def nfShMidIR (En : E64enWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [sbp, flp, thp, a, …]
  .note (.rem "sinh a = (e^a - e^-a)/2 for moderate a. The exp kernel without FMA returns (thp,") <|
  .note (.rem "flp, sbp) for a: thp + flp the mantissa of e^a, sbp holding its exponent.") <|
  .unpack (names := ["thp", "flp", "sbp"]) (efnKer64IR En)
  -- [na, sbp, flp, thp, a, …]
  (.note (.rem "\nThe same kernel at -a.") <|
   .let_ "na" (.neg64 (.var (.succ (.succ (.succ .zero)))))
  -- [sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.unpack (names := ["thn", "fln", "sbn"]) (efnKer64IR En)
  -- [qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "qp, qn: half of the two powers of two, so P = thp*qp and N = thn*qn are exact.") <|
   .let_ "qp" (scaleIR (.f64 wHalf64) (.var (.succ (.succ (.succ (.succ .zero))))))
  -- [qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "qn" (scaleIR (.f64 wHalf64) (.var (.succ .zero)))
  -- [P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "P" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.var (.succ .zero)))
  -- [N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "N" (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ .zero)))
  -- [s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.note (.rem "s = P - N and e its error (Fast2Sum, P > N); then add the low parts.") <|
   .let_ "s" (.sub64 (.var (.succ .zero)) (.var .zero))
  -- [e, s, N, P, qn, qp, sbn, fln, thn, na, sbp, flp, thp, a, …]
  (.let_ "e" (.sub64 (.sub64 (.var (.succ (.succ .zero))) (.var .zero)) (.var (.succ .zero)))
  (.add64 (.var (.succ .zero)) (.add64 (.var .zero) (.sub64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))) (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (.mul64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.var (.succ (.succ (.succ (.succ .zero)))))))))))))))))

section
variable {Γ : List Ty}

/-- `tanh`'s exp path without FMA on `a` on top of the context. -/
def nfThExpIR (En : E64enWords) : Exp (.f64 :: Γ) .f64 :=
  -- [m, a, …]
  .note (.rem "tanh a = (1/2 - A)/(1/2 + A) with A = e^(-2a)/2. The exp kernel at m = -2a") <|
  .note (.rem "(exact) gives (th, fl, sb): th + fl the mantissa of e^m, sb holding its") <|
  .note (.rem "exponent.") <|
  .let_ "m" (.neg64 (.add64 (v# 0) (v# 0)))
  -- [sb, fl, th, m, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efnKer64IR En)
  -- [q, sb, fl, th, …]
  (.note (.rem "\nq = half the power of two, so P = th*q is exact and P + F ~ A.") <|
   .let_ "q" (scaleIR (.f64 wHalf64) (v# 0))
  -- [P, q, sb, fl, th, …]
  (.let_ "P" (.mul64 (v# 3) (v# 0))
  -- [F, P, …]
  (.let_ "F" (.mul64 (v# 3) (v# 1))
  -- [Ph, F, P, …]
  (.note (.rem "Renormalize to Ph + Pl ~ A (Fast2Sum, exact).") <|
   .let_ "Ph" (.add64 (v# 1) (v# 0))
  -- [Pl, Ph, F, P, …]
  (.let_ "Pl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [nh, Pl, Ph, …]
  (.note (.rem "\nNumerator 1/2 - A = nh + nl and denominator 1/2 + A = dh + dl, both kept as") <|
   .note (.rem "unevaluated sums.") <|
   .let_ "nh" (.sub64 (.f64 wHalf64) (v# 1))
  -- [dh, nh, Pl, Ph, …]
  (.let_ "dh" (.add64 (.f64 wHalf64) (v# 2))
  -- [nl, dh, nh, Pl, Ph, …]
  (.let_ "nl" (.sub64 (.sub64 (.sub64 (.f64 wHalf64) (v# 1)) (v# 3)) (v# 2))
  -- [dl, nl, dh, nh, Pl, Ph, …]
  (.let_ "dl" (.add64 (.sub64 (v# 4) (.sub64 (v# 1) (.f64 wHalf64))) (v# 3))
  -- [q0, dl, nl, dh, nh, …]
  (.note (.rem "\nQuotient (nh + nl)/(dh + dl): q0 = nh/dh, then correct by the remainder r") <|
   .note (.rem "(split products instead of FMA) and the low parts.") <|
   .let_ "q0" (.div64 (v# 3) (v# 2))
  -- [r, q0, dl, nl, dh, nh, …]
  (.let_ "r" nfRemIR
  (.add64 (v# 1) (.div64 (.add64 (v# 0) (.sub64 (v# 3) (.mul64 (v# 1) (v# 2)))) (v# 4)))))))))))))))

end

/-! ## Runs -/

private theorem nfDkCall_eval (pool : Nat → Binary32) {Γ : List Ty} (a p : Exp Γ .f64) (ρ : Env Γ)
    (hp : p.evalP pool ρ = a.evalP pool ρ * a.evalP pool ρ) :
    (nfDkCall a p).evalP pool ρ = dkE (a.evalP pool ρ) := by
  simp only [nfDkCall, nfDkIR, Exp.evalP, Env.pushT, hp]
  rfl

private theorem nfThPolyIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (nfThPolyIR (Γ := Γ)).evalP pool (.cons a ρ) = nfThPolyF a := by
  simp only [nfThPolyIR, nfThH3IR, Exp.evalP, Env.get]
  rfl

private theorem nfChMidIR_eval (En : E64enWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (nfChMidIR En).evalP pool (.cons a ρ) = chMidK (efnKer64 En) a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  simp only [nfChMidIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]
  rfl

private theorem nfChBigIR_eval (En : E64enWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (nfChBigIR En).evalP pool (.cons a ρ) = chBigK (efnKer64 En) dkE a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  simp only [nfChBigIR, nfDkCall, nfDkIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

private theorem nfShMidIR_eval (En : E64enWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (nfShMidIR En).evalP pool (.cons a ρ) = shMidK (efnKer64 En) a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  simp only [nfShMidIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

private theorem nfThExpIR_eval (En : E64enWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (nfThExpIR En).evalP pool (.cons a ρ) = thExpK (efnKer64 En) nfThDivF a := by
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  simp only [nfThExpIR, nfRemIR, hiIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

/-! ## The programs -/

/-- `cosh`'s `p0` without FMA. -/
def nfCoshFn64 (En : E64enWords) (name : String) : Fn1D :=
  ⟨name, coshIRG (nfChMidIR En) (nfChBigIR En)⟩

theorem nfCoshFn64_run (En : E64enWords) (name : String) (x : Binary64) :
    (nfCoshFn64 En name).run x = coshG (chMidK (efnKer64 En)) (chBigK (efnKer64 En) dkE) x :=
  coshIRG_eval (fun pool a ρ => nfChMidIR_eval En pool a ρ)
    (fun pool a ρ => nfChBigIR_eval En pool a ρ) x

/-- `sinh`'s `p0` without FMA. -/
def nfSinhFn64 (En : E64enWords) (name : String) : Fn1D :=
  ⟨name, sinhIRG shPoly64IR (nfShMidIR En) (nfChBigIR En)⟩

theorem nfSinhFn64_run (En : E64enWords) (name : String) (x : Binary64) :
    (nfSinhFn64 En name).run x =
      sinhG shPoly64F (shMidK (efnKer64 En)) (chBigK (efnKer64 En) dkE) x :=
  sinhIRG_eval (fun pool a ρ => shPoly64IR_eval pool a ρ) (fun pool a ρ => nfShMidIR_eval En pool a ρ)
    (fun pool a ρ => nfChBigIR_eval En pool a ρ) x

/-- `tanh`'s `p0` without FMA. -/
def nfTanhFn64 (En : E64enWords) (name : String) : Fn1D :=
  ⟨name, tanhIRG nfThPolyIR (nfThExpIR En)⟩

theorem nfTanhFn64_run (En : E64enWords) (name : String) (x : Binary64) :
    (nfTanhFn64 En name).run x = tanhG nfThPolyF (thExpK (efnKer64 En) nfThDivF) x :=
  tanhIRG_eval (fun pool a ρ => nfThPolyIR_eval pool a ρ)
    (fun pool a ρ => nfThExpIR_eval En pool a ρ) x

end Mathri.Sinh
