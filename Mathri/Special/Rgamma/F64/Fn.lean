/-
`rgamma` from a binary64 `tgamma` within an ulp, whose body the program calls (`rgdFn`), with
`y = tgamma(x)`, or `tgamma(x + 1)` for `-256 ≤ x < -128`:

    y NaN              +0, a negative integer
    x < -256           ±∞, of the sign of 1/Γ(x) (`Mathri.Special.Rgamma.parD`)
    -256 ≤ x < -128    16·((x/16)/y) = x/Γ(x + 1), ±∞ where |y| < 2^-1018 or |(x/16)/y| ≥ 2^1020
    y = ±∞             x for |x| < 1/4; (1/tgamma(x - 8))/((x - 1)(x - 2)…(x - 8)) for x < 179; +0 beyond
    otherwise          1/y

One step towards `0` keeps `Γ(x + 1)` a normal number wherever `1/Γ(x)` is finite, and eight steps keep
`Γ(x - 8)` finite where `1/Γ(x)` is subnormal. It has an FMA only where `tgamma` has.
-/
module

public import Mathri.Special.Rgamma.Spec
public import Mathri.Special.Rgamma.Parity
public import Mathri.Tgamma.Spec
public import Mathri.Special.F64.CallD
public import Mathri.F64.Scale
import Mathri.Special.Rgamma.F64.Real
import Mathri.Special.Rgamma.F64.Err
import Mathri.Tgamma.F64.Red
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.F64.EFT

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Rgamma.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of the magnitude. -/
def absW (x : Binary64) : BitVec 64 := bits64 x &&& 0x7fffffffffffffff#64

/-- `|e|`'s word. -/
def absIR {Γ : List Ty} (e : Exp Γ .f64) : Exp Γ .u64 := .and (.bits64 e) (.word (0x7fffffffffffffff#64))

/-- `±∞` of the sign of `1/Γ(x)`. -/
def sInf (x : Binary64) : Binary64 := if parD x < d64 0 then ninf64 else inf64

def sInfIR {Γ : List Ty} (X : Var Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 (parIR X) (.f64 0)) (.ofBits64 (.word (0xfff0000000000000#64)))
    (.ofBits64 (.word (0x7ff0000000000000#64)))

/-- `(x - 1)(x - 2)…(x - 8)`. -/
def prod8 (x : Binary64) : Binary64 :=
  (((x - d64 0x3ff0000000000000) * (x - d64 0x4000000000000000)) *
    ((x - d64 0x4008000000000000) * (x - d64 0x4010000000000000))) *
  (((x - d64 0x4014000000000000) * (x - d64 0x4018000000000000)) *
    ((x - d64 0x401c000000000000) * (x - d64 0x4020000000000000)))

def prod8IR {Γ : List Ty} (X : Var Γ .f64) : Exp Γ .f64 :=
  .mul64 (.mul64 (.mul64 (.sub64 (.var X) (.f64 0x3ff0000000000000)) (.sub64 (.var X) (.f64 0x4000000000000000)))
      (.mul64 (.sub64 (.var X) (.f64 0x4008000000000000)) (.sub64 (.var X) (.f64 0x4010000000000000))))
    (.mul64 (.mul64 (.sub64 (.var X) (.f64 0x4014000000000000)) (.sub64 (.var X) (.f64 0x4018000000000000)))
      (.mul64 (.sub64 (.var X) (.f64 0x401c000000000000)) (.sub64 (.var X) (.f64 0x4020000000000000))))

/-- `-256 ≤ x < -128`, on `y ≈ Γ(x + 1)`. -/
def leftF (y x : Binary64) : Binary64 :=
  if (absW y).toNat < (0x0050000000000000#64).toNat then sInf x
  else if (absW (x * d64 0x3fb0000000000000 / y)).toNat < (0x7fb0000000000000#64).toNat then
    x * d64 0x3fb0000000000000 / y * d64 0x4030000000000000
  else sInf x

def leftIR : Exp [.f64, .f64] .f64 :=
  .ite (.ult (absIR (v# 0)) (.word (0x0050000000000000#64))) (sInfIR (.succ .zero))
    (.let_ "" (.div64 (.mul64 (v# 1) (.f64 0x3fb0000000000000)) (v# 0))
      (.ite (.ult (absIR (v# 0)) (.word (0x7fb0000000000000#64))) (.mul64 (v# 0) (.f64 0x4030000000000000))
        (sInfIR (.succ (.succ .zero)))))

/-- From `-128` on, on `y ≈ Γ(x)`, `s` the `tgamma`. -/
def rightF (s : Binary64 → Binary64) (y x : Binary64) : Binary64 :=
  if absW y = 0x7ff0000000000000#64 then
    if (absW x).toNat < (0x3fd0000000000000#64).toNat then x
    else if (absW x).toNat < (0x4066600000000000#64).toNat then
      d64 0x3ff0000000000000 / s (x - d64 0x4020000000000000) / prod8 x
    else zero64
  else d64 0x3ff0000000000000 / y

def rightIR (cn : String) (s : Fn1D) : Exp [.f64, .f64] .f64 :=
  .ite (.eq (absIR (v# 0)) (.word (0x7ff0000000000000#64)))
    (.ite (.ult (absIR (v# 1)) (.word (0x3fd0000000000000#64))) (v# 1)
      (.ite (.ult (absIR (v# 1)) (.word (0x4066600000000000#64)))
        (.div64 (.div64 (.f64 0x3ff0000000000000) (callD cn s (.sub64 (v# 1) (.f64 0x4020000000000000))))
          (prod8IR (.succ .zero)))
        (.f64 0)))
    (.div64 (.f64 0x3ff0000000000000) (v# 0))

/-- The argument of `tgamma`. -/
def argF (x : Binary64) : Binary64 :=
  if (0xc060000000000000#64).toNat < (bits64 x).toNat then (if (0xc070000000000000#64).toNat < (bits64 x).toNat then x else x + d64 0x3ff0000000000000) else x

def argIR : Exp [.f64] .f64 :=
  .ite (.ult (.word (0xc060000000000000#64)) (.bits64 (v# 0)))
    (.ite (.ult (.word (0xc070000000000000#64)) (.bits64 (v# 0))) (v# 0)
      (.add64 (v# 0) (.f64 0x3ff0000000000000))) (v# 0)

/-- A finite `x`, on `y ≈ Γ` at `argF x`. -/
def finF (s : Binary64 → Binary64) (y x : Binary64) : Binary64 :=
  if (0x7ff0000000000000#64).toNat < (absW y).toNat then zero64
  else if (0xc060000000000000#64).toNat < (bits64 x).toNat then (if (0xc070000000000000#64).toNat < (bits64 x).toNat then sInf x else leftF y x)
  else rightF s y x

def finIR (cn : String) (s : Fn1D) : Exp [.f64, .f64] .f64 :=
  .ite (.ult (.word (0x7ff0000000000000#64)) (absIR (v# 0))) (.f64 0)
    (.ite (.ult (.word (0xc060000000000000#64)) (.bits64 (v# 1)))
      (.ite (.ult (.word (0xc070000000000000#64)) (.bits64 (v# 1))) (sInfIR (.succ .zero)) leftIR)
      (rightIR cn s))

/-- The model of `rgdFn`. -/
def rgdF (s : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < (0x7ff0000000000000#64).toNat then finF s (s (argF x)) x
  else if bits64 x = 0x7ff0000000000000#64 then zero64 else ExecFloat.Binary.ofNatBits 0x7ff8000000000000

/-- The program, `tgamma` the program `s` as the C function `cn`. -/
def rgdFn (name cn : String) (s : Fn1D) : Fn1D :=
  ⟨name, .ite (.ult (absIR (v# 0)) (.word (0x7ff0000000000000#64)))
    (.let_ "" (callD cn s argIR) (finIR cn s))
    (.ite (.eq (.bits64 (v# 0)) (.word (0x7ff0000000000000#64))) (.f64 0)
      (.ofBits64 (.word (0x7ff8000000000000#64))))⟩

theorem sInfIR_eval {Γ : List Ty} (X : Var Γ .f64) (ρ : Env Γ) : (sInfIR X).eval ρ = sInf (ρ.get X) := by
  have e := parIR_eval X ρ
  simp only [Exp.eval] at e
  unfold sInfIR sInf
  simp only [Exp.eval, Exp.evalP, decide_eq_true_eq, e]
  rfl

theorem leftIR_eval (y x : Binary64) : leftIR.eval (.cons y (.cons x .nil)) = leftF y x := by
  have e1 := sInfIR_eval (Γ := [.f64, .f64]) (.succ .zero) (.cons y (.cons x .nil))
  have e2 := sInfIR_eval (Γ := [.f64, .f64, .f64]) (.succ (.succ .zero))
    (.cons (x * d64 0x3fb0000000000000 / y) (.cons y (.cons x .nil)))
  simp only [Exp.eval, Env.get] at e1 e2
  unfold leftIR leftF absW absIR bits64
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq, e1, e2]

theorem rightIR_eval (cn : String) (s : Fn1D) (y x : Binary64) :
    (rightIR cn s).eval (.cons y (.cons x .nil)) = rightF s.run y x := by
  unfold rightIR rightF absW absIR bits64
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

theorem finIR_eval (cn : String) (s : Fn1D) (y x : Binary64) :
    (finIR cn s).eval (.cons y (.cons x .nil)) = finF s.run y x := by
  have e1 := sInfIR_eval (Γ := [.f64, .f64]) (.succ .zero) (.cons y (.cons x .nil))
  have e2 := leftIR_eval y x
  have e3 := rightIR_eval cn s y x
  simp only [Exp.eval, Env.get] at e1 e2 e3
  unfold finIR finF absW absIR bits64
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq, e1, e2, e3]
  split_ifs <;> rfl

theorem argIR_eval (x : Binary64) : argIR.eval (.cons x .nil) = argF x := by
  unfold argIR argF bits64
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]

theorem rgdFn_run (name cn : String) (s : Fn1D) : (rgdFn name cn s).run = rgdF s.run := by
  funext x
  have e := finIR_eval cn s (s.run (argF x)) x
  have e2 : (callD cn s argIR).eval (.cons x .nil) = s.run (argF x) := by rw [callD_eval, argIR_eval]
  simp only [Exp.eval] at e e2
  unfold Fn1D.run rgdFn rgdF absW absIR bits64
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq, e2, e]
  split_ifs <;> rfl

end Mathri.Special.Rgamma.F64
