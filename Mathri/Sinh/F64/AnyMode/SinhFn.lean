/-
The binary64 `sinh` program of every rounding mode (`Mathri.Sinh.shaFn`), with FMA, as a MathriIR
program and its Lean model, every operation rounding in the caller's mode `m`. It runs on
`|x| < 700`, which the C entry checks before it (`Mathri.AltMode64`). With `a = |x|`:

    a < 2^-26          x                                              within 2^-54·|x| of sinh x
    a < 1/8            fixDD(a, a·(a²·q)),  q = fma(a², fma(a², fma(a², S9, S7), S5), S3)
    a ≤ 22             `exp_cr`'s kernel on a and -a, as `cosh`'s (`Mathri.Sinh.chaF`), and
                       h = th - N,  e = (th - h) - N,  l = fma(-fl2, D, fl) + e
                       fixDD(h, l)·2^ie·(1/2)
    otherwise          fixDD(th, fl)·2^ie·(1/2)                       e^-a below 2^-63·e^a

then the sign of `x`. `S3 … S9` are `p0`'s coefficients (`Mathri.Sinh.wS3d`).
-/
module

public import Mathri.Sinh.F64.AnyMode.Fn
public import Mathri.Sinh.F64.SinhFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 fixDD)
open Mathri.Exp (E64eWords acKer acKerIR acKerIR_evalM)

/-- `1/8`: below it, the polynomial. -/
def wT3 : BitVec 64 := 0x3fc0000000000000#64
/-- The sign bit. -/
def wSignB : BitVec 64 := 0x8000000000000000#64

/-! ## The Lean model -/

/-- The small path: `fixDD(a, a·(a²·q))`. -/
noncomputable def shaSmall (m : Mode) (a : Binary64) : Binary64 :=
  let s := ExecFloat.Binary.mul a a m
  let q := ExecFloat.Binary.fma s (ExecFloat.Binary.fma s
    (ExecFloat.Binary.fma s (d64 wS9d) (d64 wS7d) m) (d64 wS5d) m) (d64 wS3d) m
  fixDD m a (ExecFloat.Binary.mul a (ExecFloat.Binary.mul s q m) m)

/-- The double-double of the middle path, before `fixDD`. -/
noncomputable def shaMidHL (m : Mode) (k k2 : Binary64 × Binary64 × BitVec 64) :
    Binary64 × Binary64 :=
  let D := chaD k.2.2 k2.2.2
  let N := ExecFloat.Binary.mul k2.1 D m
  let h := ExecFloat.Binary.sub k.1 N m
  let e := ExecFloat.Binary.sub (ExecFloat.Binary.sub k.1 h m) N m
  (h, ExecFloat.Binary.add (ExecFloat.Binary.fma (-k2.2.1) D k.2.1 m) e m)

/-- The result on `a = |x|`, `ax` its word, from `2^-26` up. -/
noncomputable def shaR (E : E64eWords) (m : Mode) (a : Binary64) (ax : BitVec 64) : Binary64 :=
  if ax.toNat < wT3.toNat then shaSmall m a
  else
    let k := acKer E m a
    if (d64 wT22 : Binary64) < a then
      ExecFloat.Binary.mul (scaleF (fixDD m k.1 k.2.1) k.2.2) (d64 wHalfC) m
    else
      let k2 := acKer E m (-a)
      let hl := shaMidHL m k k2
      ExecFloat.Binary.mul (scaleF (fixDD m hl.1 hl.2) k.2.2) (d64 wHalfC) m

/-- The program in the mode `m`. -/
noncomputable def shaF (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wAbsMask
  if ax.toNat < wT26.toNat then x
  else
    let r := shaR E m (ExecFloat.Binary.ofNatBits ax.toNat) ax
    if ux.toNat < wSignB.toNat then r else -r

/-! ## The program -/

/-- The program on `x` (variable 0). -/
def shaIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ux: [ux, x]
  .note (.rem "sinh x for |x| < 700, every operation in the caller's rounding mode. a = |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  -- ax: [ax, ux, x]
  (.let_ "ax" (.and (v# 0) (.word wAbsMask))
  (.note (.rem "a < 2^-26: x is within 2^-54 |x| of sinh x.") <|
  .ite (.ult (v# 0) (.word wT26)) (.flag .underflow (v# 2) (v# 2))
  -- a: [a, ax, ux, x]
  (.let_ "a" (.ofBits64 (v# 0))
  -- r: [r, a, ax, ux, x]
  (.note (.rem "r = sinh a") <|
  .let_ "r" (.ite (.ult (v# 1) (.word wT3))
    -- s: [s, a, …]
    (.note (.rem "a < 1/8: sinh a ~ a + a s q(s), s = a^2, q odd Taylor terms up to a^9") <|
    .let_ "s" (.mul64 (v# 0) (v# 0))
    -- q: [q, s, a, …]
    (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wS9d) (.f64 wS7d)) (.f64 wS5d))
      (.f64 wS3d))
    -- [l, h, q, s, a, …]
    (.note (.rem "faithful end of the double-double (a, a s q)") <|
    .let_ "h" (v# 2) (.let_ "l" (.mul64 (v# 3) (.mul64 (v# 2) (v# 1))) fixIR))))
    -- [sb, fl, th, a, …]
    (.note (.rem "a >= 1/8: exp kernel on a, (th + fl) 2^ie ~ e^a") <|
    withKer E
    (.note (.rem "a > 22: e^-a is below 2^-63 e^a, so sinh a ~ e^a / 2") <|
    .ite (.lt64 (.f64 wT22) (v# 3))
      (.mul64 (scaleIR (.let_ "h" (v# 2) (.let_ "l" (v# 2) fixIR)) (v# 0)) (.f64 wHalfC))
    -- na: [na, sb, fl, th, a, …]
    (.note (.rem "1/8 <= a <= 22: (e^a - e^-a) / 2; second kernel on -a") <|
    .let_ "na" (.neg64 (v# 3))
    -- [sb2, fl2, th2, na, sb, fl, th, a, …]
    (withKer E
    -- D: [D, sb2, fl2, th2, na, sb, fl, th, …]
    (.note (.rem "D = 2^(ie2 - ie), by the exponent field; N = th2 D is exact") <|
    .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
        (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
    -- N: [N, D, sb2, fl2, th2, na, sb, fl, th, …]
    (.let_ "N" (.mul64 (v# 3) (v# 0))
    -- h: [h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
    (.note (.rem "h + e = th - N (Fast2Sum), then l adds the low parts fl and fl2 D") <|
    .let_ "h" (.sub64 (v# 8) (v# 0))
    -- e: [e, h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
    (.let_ "e" (.sub64 (.sub64 (v# 9) (v# 0)) (v# 1))
    -- l: [l, e, h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
    (.let_ "l" (.add64 (.fma64 (.neg64 (v# 5)) (v# 3) (v# 9)) (v# 0))
      (.mul64 (scaleIR (.let_ "hh" (v# 2) (.let_ "ll" (v# 1) fixIR)) (v# 9)) (.f64 wHalfC))))))))))))
  -- the sign of x: [r, a, ax, ux, x]
    (.note (.rem "restore the sign of x") <|
    .ite (.ult (v# 3) (.word wSignB)) (v# 0) (.neg64 (v# 0)))))))

/-- The program, named `name`. -/
def shaFn (E : E64eWords) (name : String) : Fn1D := ⟨name, shaIR E⟩

theorem shaFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (shaFn E name).runM m x = shaF E m x := by
  unfold shaFn shaF shaR shaSmall shaMidHL chaD Fn1D.runM shaIR withKer fixIR scaleIR scaleF fixDD
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, acKerIR_evalM, decide_eq_true_eq]

end Mathri.Sinh
