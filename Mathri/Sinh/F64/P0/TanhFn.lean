/-
The binary64 `tanh`'s `p0` with one division, as a MathriIR program and its Lean model: the shell
of `Mathri.Sinh.tanhG` (`Mathri.Sinh.F64.TanhFn`) around two new paths on `a = |x|`.

The polynomial path (`2^-27 ≤ a < 1/8`) evaluates the same Taylor polynomial `C3 … C15` of
`tanh` by Estrin's scheme, three FMAs deep after `z⁴` instead of seven:

    z = a·a;  az = a·z;  z2 = z·z
    h = fma(z2·z2, fma(z2, C15, fma(z, C13, C11)), fma(z2, fma(z, C9, C7), fma(z, C5, C3)))
    y = fma(az, h, a)

The exp path (`1/8 ≤ a < 19.06…`) is `Mathri.Sinh.thExpK` on the kernel of `exp`, with the
quotient `(nh + nl)/(dh + dl)` by one division, a reciprocal, and one correction:

    inv = 1/dh;  q0 = nh·inv
    y = fma(fma(-q0, dh, nh) + fma(-q0, dl, nl), inv, q0)

The program needs FMA.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.TanhFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 wOne64)

/-! ## The Lean model -/

/-- The polynomial path by Estrin's scheme, on `a`. -/
def thPolyEF (a : Binary64) : Binary64 :=
  let z := a * a
  let az := a * z
  let z2 := z * z
  let p0 := ExecFloat.Binary.fma z (d64 wTC5) (d64 wTC3)
  let p1 := ExecFloat.Binary.fma z (d64 wTC9) (d64 wTC7)
  let p2 := ExecFloat.Binary.fma z (d64 wTC13) (d64 wTC11)
  let p3 := ExecFloat.Binary.fma z2 (d64 wTC15) p2
  let u := ExecFloat.Binary.fma z2 p1 p0
  let h := ExecFloat.Binary.fma (z2 * z2) p3 u
  ExecFloat.Binary.fma az h a

/-- The quotient `(nh + nl)/(dh + dl)` by one division. -/
def thDiv1F (nh nl dh dl : Binary64) : Binary64 :=
  let inv := d64 wOne64 / dh
  let q0 := nh * inv
  let r := ExecFloat.Binary.fma (-q0) dh nh
  let k := ExecFloat.Binary.fma (-q0) dl nl
  ExecFloat.Binary.fma (r + k) inv q0

/-- `p0` with one division. -/
abbrev tanhP0F64 (E : E64eWords) : Binary64 → Binary64 := tanhG thPolyEF (thExpK (efKer64F E) thDiv1F)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The polynomial path on `a` on top of the context. -/
def thPolyEIR : Exp (.f64 :: Γ) .f64 :=
  -- [z, a, …]
  .note (.rem "a < 1/8: tanh a = a + a*z*h, z = a*a, with the Taylor terms C3 ... C15 in h") <|
  .note (.rem "evaluated by Estrin's scheme, which is shallower than Horner's.") <|
  .let_ "z" (.mul64 (v# 0) (v# 0))
  -- [az, z, a, …]
  (.let_ "az" (.mul64 (v# 1) (v# 0))
  -- [z2, az, z, a, …]
  (.let_ "z2" (.mul64 (v# 1) (v# 1))
  (.fma64 (v# 1)
    (.fma64 (.mul64 (v# 0) (v# 0))
      (.fma64 (v# 0) (.f64 wTC15) (.fma64 (v# 2) (.f64 wTC13) (.f64 wTC11)))
      (.fma64 (v# 0) (.fma64 (v# 2) (.f64 wTC9) (.f64 wTC7)) (.fma64 (v# 2) (.f64 wTC5) (.f64 wTC3))))
    (v# 3))))

/-- The exp path on `a` on top of the context. -/
def thExp1IR (E : E64eWords) : Exp (.f64 :: Γ) .f64 :=
  -- [m, a, …]
  .note (.rem "tanh a = (1/2 - A)/(1/2 + A) with A = e^(-2a)/2. The exp kernel at m = -2a") <|
  .note (.rem "(exact) gives (th, fl, sb): th + fl the mantissa of e^m, sb holding its") <|
  .note (.rem "exponent.") <|
  .let_ "m" (.neg64 (.add64 (v# 0) (v# 0)))
  -- [sb, fl, th, m, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (efKer64FIR E)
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
  -- [inv, dl, nl, dh, nh, …]
  (.note (.rem "\nQuotient with one division: q0 = nh*(1/dh), corrected by the remainder of nh") <|
   .note (.rem "+ nl over dh + dl.") <|
   .let_ "inv" (.div64 (.f64 wOne64) (v# 2))
  -- [q0, inv, dl, nl, dh, nh, …]
  (.let_ "q0" (.mul64 (v# 4) (v# 0))
  (.fma64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 4) (v# 5)) (.fma64 (.neg64 (v# 0)) (v# 2) (v# 3)))
    (v# 1) (v# 0))))))))))))))

end

private theorem thPolyEIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (thPolyEIR (Γ := Γ)).evalP pool (.cons a ρ) = thPolyEF a := by
  simp only [thPolyEIR, Exp.evalP, Env.get]
  rfl

private theorem thExp1IR_eval (E : E64eWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (thExp1IR E).evalP pool (.cons a ρ) = thExpK (efKer64F E) thDiv1F a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  simp only [thExp1IR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

/-- `p0` with one division as a function. -/
def tanhP0Fn64 (E : E64eWords) (name : String) : Fn1D :=
  ⟨name, tanhIRG thPolyEIR (thExp1IR E)⟩

theorem tanhP0Fn64_run (E : E64eWords) (name : String) (x : Binary64) :
    (tanhP0Fn64 E name).run x = tanhP0F64 E x :=
  tanhIRG_eval (fun pool a ρ => thPolyEIR_eval pool a ρ) (fun pool a ρ => thExp1IR_eval E pool a ρ) x

end Mathri.Sinh
