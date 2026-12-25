/-
The binary64 `tanh` program of every rounding mode (`Mathri.Sinh.thaFn`), with FMA, as a MathriIR
program and its Lean model, every operation rounding in the caller's mode `m`. It runs on
`|x| < 19.06…` (`wOneTh64`, the C entry checks it, `Mathri.AltMode64`). With `a = |x|`:

    a < 2^-27          x                                              within 2^-53·|x| of tanh x
    a < 1/8            z = a·a,  h = fma(z, … fma(z, C15, C13) …, C3) (`p0`'s coefficients)
                       fixDD(a, a·(z·h))
    otherwise          (th, fl, sb): `exp_cr`'s kernel (`Mathri.Exp.acKer`) on -(a + a),
                       q = 2^(ie - 1) by the word,  P = th·q,  F = fl·q
                       Ph = P + F,  Pl = F - (Ph - P)
                       nh = 1/2 - Ph,  nl = ((1/2 - nh) - Ph) - Pl
                       dh = 1/2 + Ph,  dl = (Ph - (dh - 1/2)) + Pl
                       q0 = nh/dh,  r = fma(-q0, dh, nh),  ql = (r + (nl - q0·dl))/dh
                       fixDD(q0, ql)

then the sign of `x`. `p0`'s program in round-to-nearest (`Mathri.Sinh.thExpF`) has the same
steps up to the last addition `q0 + ql`, which `fixDD` replaces (`Mathri.F64.fixDD`).
-/
module

public import Mathri.Sinh.F64.AnyMode.SinhFn
public import Mathri.Sinh.F64.TanhFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 fixDD)
open Mathri.Exp (E64eWords acKer acKerIR acKerIR_evalM)

/-- `2^-27`: below it, `x` itself. -/
def wT27 : BitVec 64 := 0x3e40000000000000#64
/-- `19.06…` (`wOneTh64`): the C entry runs the program on `|x|` below it. -/
def wTanhAny : BitVec 64 := 0x40330fc1931f09ca#64

/-! ## The Lean model -/

/-- The polynomial path: `fixDD(a, a·(z·h))`. -/
noncomputable def thaPoly (m : Mode) (a : Binary64) : Binary64 :=
  let z := ExecFloat.Binary.mul a a m
  let h := ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z
    (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 wTC15)
      (d64 wTC13) m) (d64 wTC11) m) (d64 wTC9) m) (d64 wTC7) m) (d64 wTC5) m) (d64 wTC3) m
  fixDD m a (ExecFloat.Binary.mul a (ExecFloat.Binary.mul z h m) m)

/-- The quotient: `fixDD(q0, ql)`. -/
noncomputable def thaDiv (m : Mode) (nh nl dh dl : Binary64) : Binary64 :=
  let q0 := ExecFloat.Binary.div nh dh m
  let r := ExecFloat.Binary.fma (-q0) dh nh m
  fixDD m q0 (ExecFloat.Binary.div (ExecFloat.Binary.add r
    (ExecFloat.Binary.sub nl (ExecFloat.Binary.mul q0 dl m) m) m) dh m)

/-- The numerator and the denominator `(nh, nl, dh, dl)` of the exp path, from a kernel's
`(th, fl, sb)`. -/
noncomputable def thaND (m : Mode) (k : Binary64 × Binary64 × BitVec 64) :
    Binary64 × Binary64 × Binary64 × Binary64 :=
  let q := scaleF (d64 wHalfC) k.2.2
  let P := ExecFloat.Binary.mul k.1 q m
  let F := ExecFloat.Binary.mul k.2.1 q m
  let Ph := ExecFloat.Binary.add P F m
  let Pl := ExecFloat.Binary.sub F (ExecFloat.Binary.sub Ph P m) m
  let nh := ExecFloat.Binary.sub (d64 wHalfC) Ph m
  let dh := ExecFloat.Binary.add (d64 wHalfC) Ph m
  (nh, ExecFloat.Binary.sub (ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wHalfC) nh m) Ph m)
      Pl m,
    dh, ExecFloat.Binary.add (ExecFloat.Binary.sub Ph (ExecFloat.Binary.sub dh (d64 wHalfC) m) m)
      Pl m)

/-- The exp path on `a`. -/
noncomputable def thaExp (E : E64eWords) (m : Mode) (a : Binary64) : Binary64 :=
  let nd := thaND m (acKer E m (-(ExecFloat.Binary.add a a m)))
  thaDiv m nd.1 nd.2.1 nd.2.2.1 nd.2.2.2

/-- The program in the mode `m`. -/
noncomputable def thaF (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wAbsMask
  if ax.toNat < wT27.toNat then x
  else
    let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
    let r := if ax.toNat < wT3.toNat then thaPoly m a else thaExp E m a
    if ux.toNat < wSignB.toNat then r else -r

/-! ## The program -/

/-- The program on `x` (variable 0). -/
def thaIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ux: [ux, x]
  .note (.rem "tanh x for |x| < 19.06, every operation in the caller's rounding mode. a = |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  -- ax: [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word wAbsMask))
  (.note (.rem "a < 2^-27: x is within 2^-53 |x| of tanh x.") <|
  .ite (.ult (v# 0) (.word wT27)) (.flag .underflow (v# 2) (v# 2))
  -- a: [a, ax, ux, x]
  (.let_ "a" (.ofBits64 (v# 0))
  -- r: [r, a, ax, ux, x]
  (.note (.rem "r = tanh a") <|
  .let_ "r" (.ite (.ult (v# 1) (.word wT3))
    -- z: [z, a, …]
    (.note (.rem "a < 1/8: tanh a ~ a + a z h(z), z = a^2, h the odd Taylor terms up to a^15") <|
    .let_ "z" (.mul64 (v# 0) (v# 0))
    -- h: [h, z, a, …]
    (.let_ "h" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0)
      (.fma64 (v# 0) (.f64 wTC15) (.f64 wTC13)) (.f64 wTC11)) (.f64 wTC9)) (.f64 wTC7))
      (.f64 wTC5)) (.f64 wTC3))
    -- [l, a', h, z, a, …]: fixDD(a, a·(z·h))
    (.let_ "hh" (v# 2) (.let_ "l" (.mul64 (v# 3) (.mul64 (v# 2) (v# 1))) fixIR))))
    -- [na, a, …], then [sb, fl, th, na, a, …]: the kernel on -(a + a)
    (.note (.rem "a >= 1/8: tanh a = (1/2 - e^-2a / 2) / (1/2 + e^-2a / 2); exp kernel on -2a") <|
    .let_ "na" (.neg64 (.add64 (v# 0) (v# 0)))
    (withKer E
    -- q: [q, sb, fl, th, …]
    (.note (.rem "q = 2^(ie-1); (P, F) = (th q, fl q) is e^-2a / 2, then Ph + Pl (Fast2Sum)") <|
    .let_ "q" (scaleIR (.f64 wHalfC) (v# 0))
    -- P: [P, q, sb, fl, th, …]
    (.let_ "P" (.mul64 (v# 3) (v# 0))
    -- F: [F, P, q, sb, fl, th, …]
    (.let_ "F" (.mul64 (v# 3) (v# 1))
    -- Ph: [Ph, F, P, …]
    (.let_ "Ph" (.add64 (v# 1) (v# 0))
    -- Pl: [Pl, Ph, F, P, …]
    (.let_ "Pl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
    -- nh: [nh, Pl, Ph, …]
    (.note (.rem "numerator nh + nl = 1/2 - (Ph + Pl)") <|
    .let_ "nh" (.sub64 (.f64 wHalfC) (v# 1))
    -- nl: [nl, nh, Pl, Ph, …]
    (.let_ "nl" (.sub64 (.sub64 (.sub64 (.f64 wHalfC) (v# 0)) (v# 2)) (v# 1))
    -- dh: [dh, nl, nh, Pl, Ph, …]
    (.note (.rem "denominator dh + dl = 1/2 + (Ph + Pl)") <|
    .let_ "dh" (.add64 (.f64 wHalfC) (v# 3))
    -- dl: [dl, dh, nl, nh, Pl, Ph, …]
    (.let_ "dl" (.add64 (.sub64 (v# 4) (.sub64 (v# 0) (.f64 wHalfC))) (v# 3))
    -- q0: [q0, dl, dh, nl, nh, …]
    (.note (.rem "quotient: q0 = nh/dh, one Newton correction ql = (r + nl - q0 dl) / dh") <|
    .let_ "q0" (.div64 (v# 3) (v# 1))
    -- r: [r, q0, dl, dh, nl, nh, …]
    (.let_ "r" (.fma64 (.neg64 (v# 0)) (v# 2) (v# 4))
    -- [ql, q0', r, q0, dl, dh, nl, …]: fixDD(q0, ql)
    (.let_ "hh" (v# 1) (.let_ "ql" (.div64 (.add64 (v# 1) (.sub64 (v# 5) (.mul64 (v# 2) (v# 3))))
      (v# 4)) fixIR))))))))))))))))
  -- the sign of x: [r, a, ax, ux, x]
    (.note (.rem "restore the sign of x") <|
    .ite (.ult (v# 3) (.word wSignB)) (v# 0) (.neg64 (v# 0)))))))

/-- The program, named `name`. -/
def thaFn (E : E64eWords) (name : String) : Fn1D := ⟨name, thaIR E⟩

theorem thaFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (thaFn E name).runM m x = thaF E m x := by
  unfold thaFn thaF thaPoly thaExp thaND thaDiv Fn1D.runM thaIR withKer fixIR scaleIR scaleF fixDD
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, acKerIR_evalM, decide_eq_true_eq]

end Mathri.Sinh
