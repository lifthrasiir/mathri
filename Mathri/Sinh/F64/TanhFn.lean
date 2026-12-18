/-
The binary64 `tanh` as a MathriIR program, and its Lean model. `tanh` is odd: the paths work on
`a = |x|` and the sign of `x` is flipped into the result's word (`Mathri.F64.a64Sgn`).

    ux = bits(x), ax = ux & 0x7fffffffffffffff, a = ofBits(ax) = |x|
    ax < 0x3e40000000000000 (|x| < 2^-27)    → x
    ax < 0x3fc0000000000000 (a < 1/8)        → ±(the polynomial path)
    ax < 0x40330fc1931f09ca (a < 19.06…)     → ±(the exp path)
    ax ≤ 0x7ff0000000000000                  → ±1 (RN(tanh a) = 1 from that word up; ±∞)
    otherwise                                → NaN

The polynomial path, with `C3 … C15` the binary64 Taylor coefficients of `tanh`:

    z = a·a;  h = fma(z, … fma(z, fma(z, C15, C13), C11) …, C3);  y = fma(a, z·h, a)

The exp path runs the kernel of the binary64 `exp` (`Mathri.Exp.efKer64F`) on `-2a = -(a + a)`
(exact): `(th, fl, sb)`, `th + fl ≈ 2^(-2a/log 2 - ie)`. With `q = 2^(ie - 1)` from the word (as in
`cosh`), `P + F = (th + fl)·q ≈ A = e^(-2a)/2`, renormalized to `Ph + Pl`, and `tanh a = (1/2 - A)/(1/2 + A)`:

    P = th·q;  F = fl·q                                     P exact
    Ph = P + F;  Pl = F - (Ph - P)                          Fast2Sum, exact
    nh = 0.5 - Ph;  nl = ((0.5 - nh) - Ph) - Pl             (0.5 - nh) - Ph exact
    dh = 0.5 + Ph;  dl = (Ph - (dh - 0.5)) + Pl             Ph - (dh - 0.5) exact (Fast2Sum)
    q0 = nh/dh;  r = fma(-q0, dh, nh)
    y = q0 + (r + (nl - q0·dl))/dh                          ≈ (nh + nl)/(dh + dl)

The program needs FMA (in the kernel, the polynomial and `r`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.Fn
public import Mathri.Atan.F64.Kernel

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-! ## Words -/

/-- The Taylor coefficients `C3 … C15` of `tanh`, rounded to binary64. -/
def wTC3 : Nat := 0xbfd5555555555555
def wTC5 : Nat := 0x3fc1111111111111
def wTC7 : Nat := 0xbfaba1ba1ba1ba1c
def wTC9 : Nat := 0x3f9664f4882c10fa
def wTC11 : Nat := 0xbf8226e355e6c23d
def wTC13 : Nat := 0x3f6d6d3d0e157de0
def wTC15 : Nat := 0xbf57da36452b75e3

/-- `2^-27`: below it, `x` itself. -/
def wTinyTh64 : Nat := 0x3e40000000000000
/-- `1/8`: below it, the polynomial path. -/
def wPolyTh64 : Nat := 0x3fc0000000000000
/-- The least binary64 `a` with `RN(tanh a) = 1`. -/
def wOneTh64 : Nat := 0x40330fc1931f09ca

/-! ## The Lean model -/


/-- The polynomial path, on `a`. -/
def thPolyF (a : Binary64) : Binary64 :=
  let z := a * a
  let h13 := ExecFloat.Binary.fma z (d64 wTC15) (d64 wTC13)
  let h11 := ExecFloat.Binary.fma z h13 (d64 wTC11)
  let h9 := ExecFloat.Binary.fma z h11 (d64 wTC9)
  let h7 := ExecFloat.Binary.fma z h9 (d64 wTC7)
  let h5 := ExecFloat.Binary.fma z h7 (d64 wTC5)
  let h3 := ExecFloat.Binary.fma z h5 (d64 wTC3)
  ExecFloat.Binary.fma a (z * h3) a

/-- The quotient `(nh + nl)/(dh + dl)`. -/
def thDivF (nh nl dh dl : Binary64) : Binary64 :=
  let q0 := nh / dh
  let r := ExecFloat.Binary.fma (-q0) dh nh
  q0 + (r + (nl - q0 * dl)) / dh

/-- The exp path, on `a`. -/
def thExpF (E : E64eWords) (a : Binary64) : Binary64 :=
  let r := efKer64F E (-(a + a))
  let q := scaleF (d64 wHalf64) r.2.2
  let e := Atan.a64F2S (r.1 * q) (r.2.1 * q)
  let nh := d64 wHalf64 - e.1
  let dh := d64 wHalf64 + e.1
  thDivF nh (((d64 wHalf64 - nh) - e.1) - e.2) dh ((e.1 - (dh - d64 wHalf64)) + e.2)

/-- The exp path around any kernel and any quotient `dv`: `thExpF` is `thExpK (efKer64F E) thDivF`. -/
def thExpK (ker : Ker64) (dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64)
    (a : Binary64) : Binary64 :=
  let r := ker (-(a + a))
  let q := scaleF (d64 wHalf64) r.2.2
  let e := Atan.a64F2S (r.1 * q) (r.2.1 * q)
  let nh := d64 wHalf64 - e.1
  let dh := d64 wHalf64 + e.1
  dv nh (((d64 wHalf64 - nh) - e.1) - e.2) dh ((e.1 - (dh - d64 wHalf64)) + e.2)

theorem thExpF_eq (E : E64eWords) : thExpF E = thExpK (efKer64F E) thDivF := rfl

/-- The whole function around the paths on `a = |x|`. -/
def tanhG (poly ex : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (F64.absW x).toNat < wPolyTh64 then
    if (F64.absW x).toNat < wTinyTh64 then x
    else F64.a64Sgn (poly (F64.d64 (F64.absW x).toNat)) x
  else if (F64.absW x).toNat < wOneTh64 then F64.a64Sgn (ex (F64.d64 (F64.absW x).toNat)) x
  else if (F64.absW x).toNat < 0x7ff0000000000001 then F64.a64Sgn (F64.d64 F64.wOne64) x
  else F64.d64 F64.wNaN64

/-- `p0`. -/
abbrev tanhF64 (E : E64eWords) : Binary64 → Binary64 := tanhG thPolyF (thExpF E)

/-! ## The program -/

section
variable {Γ : List Ty}

/-- `r` with the sign bit of the word `ux` flipped in. -/
def thSgnIR (r : Exp Γ .f64) (ux : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 r) (.and ux (.word 0x8000000000000000#64)))

/-- The polynomial path on `a` on top of the context. -/
def thPolyIR : Exp (.f64 :: Γ) .f64 :=
  -- [z, a, …]
  .let_ (.mul64 (v# 0) (v# 0))
  (.fma64 (v# 1) (.mul64 (v# 0)
    (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0)
      (.fma64 (v# 0) (.f64 wTC15) (.f64 wTC13)) (.f64 wTC11)) (.f64 wTC9)) (.f64 wTC7))
      (.f64 wTC5)) (.f64 wTC3))) (v# 1))

/-- The exp path on `a` on top of the context. -/
def thExpIR (E : E64eWords) : Exp (.f64 :: Γ) .f64 :=
  -- [m, a, …]
  .let_ (.neg64 (.add64 (v# 0) (v# 0)))
  -- [sb, fl, th, m, a, …]
  (.unpack (efKer64FIR E)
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
  (.let_ (.fma64 (.neg64 (v# 0)) (v# 3) (v# 4))
  (.add64 (v# 1) (.div64 (.add64 (v# 0) (.sub64 (v# 3) (.mul64 (v# 1) (v# 2)))) (v# 4)))))))))))))))

end

/-- The whole program around the paths (on `a` on top of `[ax, ux, x]`), as `tanhG`. -/
def tanhIRG (poly ex : Exp [.f64, .u64, .u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wPolyTh64)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTinyTh64))) (.flag .underflow (v# 2) (v# 2))
      (thSgnIR (.let_ (.ofBits64 (v# 0)) poly) (v# 1)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wOneTh64)))
      (thSgnIR (.let_ (.ofBits64 (v# 0)) ex) (v# 1))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
        (thSgnIR (.f64 F64.wOne64) (v# 1))
        (.ofBits64 (.word 0x7ff8000000000000#64))))))

private theorem thPolyIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (thPolyIR (Γ := Γ)).evalP pool (.cons a ρ) = thPolyF a := by
  simp only [thPolyIR, Exp.evalP, Env.get]
  rfl

private theorem thExpIR_eval (E : E64eWords) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (thExpIR E).evalP pool (.cons a ρ) = thExpF E a := by
  have hk := efKer64FIR_Eval E
  unfold Ker64IR.Eval at hk
  simp only [thExpIR, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

set_option maxRecDepth 10000 in
theorem tanhIRG_eval {poly ex : Exp [.f64, .u64, .u64, .f64] .f64}
    {polyF exF : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      poly.evalP pool (.cons a ρ) = polyF a)
    (he : ∀ (pool : Nat → Binary32) (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
      ex.evalP pool (.cons a ρ) = exF a) (x : Binary64) :
    (tanhIRG poly ex).eval (.cons x .nil) = tanhG polyF exF x := by
  unfold tanhIRG tanhG Exp.eval
  simp only [Exp.evalP, Env.get, thSgnIR, decide_eq_true_eq, hp, he]
  simp only [BitVec.toNat_ofNat, show wPolyTh64 % 2 ^ 64 = wPolyTh64 by decide,
    show wTinyTh64 % 2 ^ 64 = wTinyTh64 by decide, show wOneTh64 % 2 ^ 64 = wOneTh64 by decide]
  rfl

/-- `p0` as a function. -/
def tanhFn64 (E : E64eWords) (name : String) : Fn1D :=
  ⟨name, tanhIRG thPolyIR (thExpIR E)⟩

theorem tanhFn64_run (E : E64eWords) (name : String) (x : Binary64) :
    (tanhFn64 E name).run x = tanhF64 E x :=
  tanhIRG_eval (fun pool a ρ => thPolyIR_eval pool a ρ) (fun pool a ρ => thExpIR_eval E pool a ρ) x

end Mathri.Sinh
