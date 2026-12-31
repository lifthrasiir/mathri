/-
The binary64 `tanh` programs of the directed modes without FMA on every finite `x`, as MathriIR programs
and their Lean models (`Mathri.Sinh.thNf`): the faithful one (`cr = false`) and the correctly rounding one
(`cr = true`), which returns NaN when it cannot decide. `tanh a = E/(E + 2)` with `E = e^(2a) - 1`, for
`a = |x|`:

    a < 2^-27  `x` itself, faithful; correctly rounded, `x` stepped toward zero (`Mathri.F64.subStepM`)
    a < 1/32   (s, l, W) = `Mathri.Expm1.polyArmNf` on 2a;  ch + cl = 2 + s + l
    a < 20     (s, l, W, 2^ie) = `Mathri.Expm1.expArmNf` on 2a;  ch + cl = (th + fl) + 2^-ie
    otherwise  c - c·2^-100 for c = ±1 with the sign of x, which rounds as tanh x does

then `(q, t) = Mathri.F64.qtNf (s, l, ch, cl)` and, on `±(q, t)`, `Mathri.F64.fixDD` or the rounding test
`Mathri.Expm1.zwF` with the width `1.125·(qW + W)/ch + q·2^-80`.

`mathri_tanh_pN` runs the first outside round-to-nearest (`Mathri.AltMode64`), `mathri_tanh_cr` the second
(`Mathri.AltDir64`).
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhCrFn
public import Mathri.Expm1.F64.AnyMode.NoFma.Fn
public import Mathri.F64.QuotNoFmaM
public import Mathri.F64.TinyStep

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp (acKerNf acKerNfIR acKerNfIR_evalM)
open Mathri.Expm1 (zwF zwIR polyArmNf polyNfIR polyNfIR_evalM polyNfEnv expArmNf armK powW wOneM
  ArmCtx kerArmNfIR kerArmNfIR_evalM armNfEnv)

/-- The words of `2^-27`, below which `tanh x` is next to `x`. -/
def wThNfT27 : BitVec 64 := 0x3e40000000000000#64

/-! ## The Lean model -/

/-- The width of the test. -/
noncomputable def thWidNf (m : Mode) (W ch q : Binary64) : Binary64 :=
  ExecFloat.Binary.add
    (ExecFloat.Binary.mul (ExecFloat.Binary.div
      (ExecFloat.Binary.add (ExecFloat.Binary.mul q W m) W m) ch m) (d64 wThW) m)
    (ExecFloat.Binary.mul q (d64 wThF) m) m

/-- The quotient and its end. -/
noncomputable def thNfEnd (m : Mode) (cr : Bool) (sg : BitVec 64) (s l ch cl W : Binary64) : Binary64 :=
  let p := qtNf m s l ch cl
  if cr then zwF m (thSign sg p.1) (thSign sg p.2) (thWidNf m W ch p.1) id
  else fixDD m (thSign sg p.1) (thSign sg p.2)

/-- The path of small `a`, on `y = 2a`. -/
noncomputable def thNfSmall (m : Mode) (cr : Bool) (sg : BitVec 64) (y : Binary64) : Binary64 :=
  let p := polyArmNf m y
  let ch := ExecFloat.Binary.add (d64 wTh2) p.1 m
  let cl := ExecFloat.Binary.add
    (ExecFloat.Binary.sub p.1 (ExecFloat.Binary.sub ch (d64 wTh2) m) m) p.2.1 m
  thNfEnd m cr sg p.1 p.2.1 ch cl p.2.2

/-- The path of the kernel, on `y = 2a`. -/
noncomputable def thNfMid (m : Mode) (cr : Bool) (sg : BitVec 64) (y : Binary64) : Binary64 :=
  let r := acKerNf m y
  let p := expArmNf m y r.1 r.2.1 r.2.2
  let mm := powW (-(armK r.2.2))
  let ch := ExecFloat.Binary.add r.1 mm m
  let cl := ExecFloat.Binary.add
    (ExecFloat.Binary.sub mm (ExecFloat.Binary.sub ch r.1 m) m) r.2.1 m
  thNfEnd m cr sg p.1 p.2.1 ch cl p.2.2.1

/-- The program in the mode `m`, faithful or (`cr`) rounded or NaN. -/
noncomputable def thNf (m : Mode) (cr : Bool) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wThAbs
  let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
  let sg := ux &&& wThSign
  if ax.toNat < wTh20.toNat then
    let y := ExecFloat.Binary.add a a m
    if ax.toNat < wTh32.toNat then
      if ax.toNat < wThNfT27.toNat then (if cr then subStepM m false x else x)
      else thNfSmall m cr sg y
    else thNfMid m cr sg y
  else
    ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits (sg ||| wOneM).toNat)
      (ExecFloat.Binary.ofNatBits (sg ||| wThTiny).toNat) m

/-! ## The program -/

/-- `thNfEnd` on the variables `s`, `l`, `ch`, `cl`, `W` and `sg`. -/
def thNfEndIR (cr : Bool) {Γ : List Ty} (s l ch cl : Exp Γ .f64) (W2 ch2 : Exp (.f64 :: .f64 :: Γ) .f64)
    (sg2 : Exp (.f64 :: .f64 :: Γ) .u64)
    (sg3 : Exp (.f64 :: .f64 :: .f64 :: Γ) .u64)
    (sg4 : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .u64) : Exp Γ .f64 :=
  -- [t, q, …]
  qtNfCall s l ch cl <|
    if cr then
      .note (.rem "tanh a ~ q + t; the width of the test is above its error.") <|
      -- [wq, t, q, …]
        .let_ "wq" (.add64 (.mul64 (.div64 (.add64 (.mul64 (v# 1) W2) W2) ch2) (.f64 wThW))
          (.mul64 (v# 1) (.f64 wThF)))
      -- [sq, wq, t, q, …]
      (.note (.rem "Give q and t the sign of x.") <|
        .let_ "sq" (.ofBits64 (.xor (.bits64 (v# 2)) sg3))
      -- [st, sq, wq, t, q, …]
      (.let_ "st" (.ofBits64 (.xor (.bits64 (v# 2)) sg4))
      -- [w, st, sq, …]
      (.let_ "w" (v# 2)
      (zwIR (v# 1)))))
    else
      .note (.rem "tanh a ~ q + t; give both the sign of x, and renormalise.") <|
        .let_ "sq" (.ofBits64 (.xor (.bits64 (v# 1)) sg2))
      (.let_ "st" (.ofBits64 (.xor (.bits64 (v# 1)) sg3))
      (.let_ "sh" (v# 1) (.let_ "tl" (v# 1) fixDDIR)))

/-- The program on `x` (variable 0). -/
def thNfIR (cr : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ux: [ux, x]
  .note (.rem "tanh x = E/(E + 2), E = e^(2a) - 1 and a = |x|, every operation in the caller's \
      rounding mode, without FMA.") <|
    .let_ "ux" (.bits64 (v# 0))
  -- ax: [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word wThAbs))
  -- a: [a, ax, ux, x]
  (.let_ "a" (.ofBits64 (v# 0))
  -- sg: [sg, a, ax, ux, x]
  (.let_ "sg" (.and (v# 2) (.word wThSign))
  (.ite (.ult (v# 2) (.word wTh20))
  -- y: [y, sg, a, ax, ux, x]
  (.let_ "y" (.add64 (v# 1) (v# 1))
  (.ite (.ult (v# 3) (.word wTh32))
    (.ite (.ult (v# 3) (.word wThNfT27))
      (.note (.rem "a < 2^-27: tanh x is next to x, toward zero.") <|
        if cr then subStepIR false (v# 4) (v# 5) else .flag .underflow (v# 5) (v# 5))
    (.note (.rem "a < 1/32: E by the polynomial of expm1.") <| polyNfIR (
      -- [ch, w, l, …]
      .let_ "ch" (.add64 (.f64 wTh2) (v# 8))
      (.let_ "cl" (.add64 (.sub64 (v# 9) (.sub64 (v# 0) (.f64 wTh2))) (v# 2))
        (thNfEndIR cr (v# 10) (v# 3) (v# 1) (v# 0) (v# 4) (v# 3) (v# 17) (v# 18) (v# 19))))))
    (.note (.rem "Else E = 2^ie*(th + fl) - 1 by the kernel of exp, and E + 2 likewise.") <|
      kerArmNfIR (
      -- [ch, w, l, e, s, aa, b, a, neg, nm, mm, two, K, sb, fl, th, …]
      .let_ "ch" (.add64 (v# 14) (v# 9))
      (.let_ "cl" (.add64 (.sub64 (v# 10) (.sub64 (v# 0) (v# 15))) (v# 14))
        (thNfEndIR cr (v# 5) (v# 3) (v# 1) (v# 0) (v# 4) (v# 3) (v# 20) (v# 21) (v# 22)))))))
    (.note (.rem "a >= 20: 1 - tanh a < 2^-55, so tanh a rounds as 1 - 2^-100 does.") <|
      .sub64 (.ofBits64 (.or (v# 0) (.word wOneM)))
        (.ofBits64 (.or (v# 0) (.word wThTiny))))))))

/-- The program, named `name`. -/
def thNfFn (cr : Bool) (name : String) : Fn1D := ⟨name, thNfIR cr⟩

theorem thNfFn_runM (cr : Bool) (name : String) (m : Mode) (x : Binary64) :
    (thNfFn cr name).runM m x = thNf m cr x := by
  cases cr <;>
    simp only [thNfFn, Fn1D.runM, thNfIR, thNf, thNfSmall, thNfMid, thNfEnd, thSign, thWidNf, thNfEndIR,
      Exp.evalM, Env.get, polyNfIR_evalM, kerArmNfIR_evalM, qtNfCall_evalM, subStepIR_evalM, fixDDIR_evalM,
      zwIR, zwF, polyNfEnv, armNfEnv, decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false] <;>
    rfl

end Mathri.Sinh
