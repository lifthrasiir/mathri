/-
The midpoint test of the correctly rounded binary64 `hypot` (`hkHard`) as a program (`hardIR`),
and its run (`hardIR_eval`).
-/
import Mathri.Hypot.F64.CR.Hard
import Mathri.IR

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats

/-- The significand of a word with its implicit bit. -/
def sigIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .u64 :=
  .iadd (.and w (.word 0x000fffffffffffff#64)) (.word 0x0010000000000000#64)

/-- The midpoint test, of the parameters `[X, Y, lo, hi]`. -/
def hardIR : Exp [.f64, .f64, .f64, .f64] .f64 :=
  -- [hi, lo, Y, X]; wX: [wX, hi, lo, Y, X]
  .let_ (.bits64 (.var (.succ (.succ (.succ .zero)))))
  -- wY: [wY, wX, hi, lo, Y, X]
  (.let_ (.bits64 (.var (.succ (.succ (.succ .zero)))))
  -- wc: [wc, wY, wX, hi, lo, Y, X]
  (.let_ (.bits64 (.var (.succ (.succ (.succ .zero)))))
  -- sc: [sc, wc, wY, wX, hi, lo, Y, X]
  (.let_ (sigIR (.var .zero))
  -- N = (2·sc + 1)·(dc + 1): [N, sc, wc, wY, wX, hi, lo, Y, X]
  (.let_ (.imul (.iadd (.iadd (.var .zero) (.var .zero)) (.word 1#64))
      (.iadd (.isub (.shr (.var (.succ .zero)) 52) (.shr (.var (.succ (.succ (.succ .zero)))) 52)) (.word 1#64)))
  -- D: [D, N, sc, wc, wY, wX, hi, lo, Y, X]
  (.let_ (.iadd
      (.imul
        (.isub (.imul (.imul (.word 4#64) (sigIR (.var (.succ (.succ (.succ (.succ .zero))))))) (sigIR (.var (.succ (.succ (.succ (.succ .zero)))))))
          (.imul (.var .zero) (.var .zero)))
        (.table T4 (.trunc (.isub (.shr (.var (.succ (.succ (.succ (.succ .zero))))) 52) (.shr (.var (.succ (.succ (.succ .zero)))) 52)))))
      (.imul (.imul (.word 4#64) (sigIR (.var (.succ (.succ (.succ .zero)))))) (sigIR (.var (.succ (.succ (.succ .zero)))))))
    (.ite (.ult (.var .zero) (.word 1#64))
      (.add64 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.ofBits64 (.shl (.isub (.shr (.var (.succ (.succ (.succ .zero)))) 52) (.word 53#64)) 52)))
      (.ite (.ult (.var .zero) (.word 0x8000000000000000#64)) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))

theorem hardIR_eval (X Y lo hi : Binary64) :
    hardIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons hi (.cons lo (.cons Y (.cons X .nil)))) = hkHard X Y lo hi := by
  simp only [hardIR, sigIR, hkHard, hardD, sigW, halfUlpW, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Hypot.F64
