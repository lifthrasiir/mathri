/-
The midpoint test of the correctly rounded binary64 `hypot` (`hkHard`) as a program (`hardIR`),
and its run (`hardIR_eval`).
-/
module

public import Mathri.Hypot.F64.CR.Hard
public import Mathri.IR

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats

/-- The significand of a word with its implicit bit. -/
def sigIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (.and w (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64)

/-- The midpoint test, of the parameters `[X, Y, lo, hi]`. -/
def hardIR : Exp [.f64, .f64, .f64, .f64] .f64 :=
  -- [hi, lo, Y, X]; wX: [wX, hi, lo, Y, X]
  .note (.rem
    "The ends lo < hi round differently. With c = lo, decide exactly whether the root of") <|
  .note (.rem
    "X^2 + Y^2 is below, at or above the midpoint c + ulp(c)/2, in integers modulo 2^64.") <|
  .let_ "wX" (.bits64 (v# 3))
  -- wY: [wY, wX, hi, lo, Y, X]
  (.let_ "wY" (.bits64 (v# 3))
  -- wc: [wc, wY, wX, hi, lo, Y, X]
  (.let_ "wc" (.bits64 (v# 3))
  -- sc: [sc, wc, wY, wX, hi, lo, Y, X]
  (.let_ "sc" (sigIR (v# 0))
  -- N = (2·sc + 1)·(dc + 1): [N, sc, wc, wY, wX, hi, lo, Y, X]
  (.note (.rem
    "N = (2 sc + 1) 2^dc is the midpoint in units of ulp(X)/2 (dc = exponent difference).") <|
    .let_ "N" (.imul (.iadd (.iadd (v# 0) (v# 0)) (.word 1#64))
      (.iadd (.isub (.shr (v# 1) 52) (.shr (v# 3) 52)) (.word 1#64)))
  -- D: [D, N, sc, wc, wY, wX, hi, lo, Y, X]
  (.note (.rem
    "D = X^2 + Y^2 - midpoint^2, scaled to an integer; the true value fits in 64 bits.") <|
    .let_ "D" (.iadd
      (.shlv
        (.isub (.imul (.imul (.word 4#64) (sigIR (v# 4))) (sigIR (v# 4)))
          (.imul (v# 0) (v# 0)))
        (.shl (.and (.isub (.shr (v# 4) 52) (.shr (v# 3) 52)) (.word 31#64)) 1))
      (.imul (.imul (.word 4#64) (sigIR (v# 3))) (sigIR (v# 3))))
    (.note (.rem "D = 0 is a tie: round c + ulp(c)/2 to even. D > 0 gives hi, D < 0 gives lo.") <|
     .ite (.ult (v# 0) (.word 1#64))
      (.add64 (v# 7) (.ofBits64 (.shl (.isub (.shr (v# 3) 52) (.word 53#64)) 52)))
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) (v# 6) (v# 7))))))))

theorem hardIR_eval (X Y lo hi : Binary64) :
    hardIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons hi (.cons lo (.cons Y (.cons X .nil)))) = hkHard X Y lo hi := by
  simp only [hardIR, sigIR, hkHard, hardD, hardDk, hardSh, sigW, halfUlpW, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Hypot.F64
