/-
The binary64 `tanh` within 4 ulp (`mathri_tanh_p2_tab`), as a MathriIR program and its Lean model:
the table, the reduction and the polynomials of `mathri_tanh_cr`'s first stage
(`Mathri.Sinh.tqKerIR`), without the low words of the table and the parts of the quotient.

    if 1/16 ≤ |x| < 20
      T, A                                    row of x: tanh c and 1 - tanh² c, to nearest
      c = x with its low 47 bits 100…0        the midpoint, with the sign of x
      r = x - c                               exact;  |r| ≤ 1/4
      w = r²;  n = r·fma(w, 2/21, 1);  q = fma(w, fma(w, 1/105, 3/7), 1)      tanh r ≈ n/q
      Ts = T·sign(x);  y = Ts + (A·n)/fma(Ts, n, q)
    else slow(x)

`slow` is a whole program within 4 ulp.
-/
module

public import Mathri.Promise.Far
public import Mathri.Sinh.F64.CR.TanhQuickFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 a64Sgn wSgn64 wOne64)

/-! ## The Lean model -/

/-- The numerator `r·(1 + 2/21·r²)`. -/
def t2N (r : Binary64) : Binary64 := r * ExecFloat.Binary.fma (r * r) (d64 tqW1) (d64 wOne64)

/-- The correction, `A·n/(q + Ts·n)`. -/
def t2L (Ts A r : Binary64) : Binary64 :=
  A * t2N r / ExecFloat.Binary.fma Ts (t2N r) 
    (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) (d64 tqW2) (d64 tqW3)) (d64 wOne64))

/-- The fast path. -/
def t2F (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  a64Sgn (tqTabF T x 0#64) x + t2L (a64Sgn (tqTabF T x 0#64) x) (tqTabF T x 2#64) (x - tqMid x)

/-! ## The program -/

/-- The program. -/
def tanhP2TabFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoT wWideHiT
    -- i: [i, x]
    (.note (.rem "tanh c = T and 1 - tanh^2 c = A at the midpoint c of the interval of |x|, row i") <|
    .let_ "i" (.shl (.isub (.shr (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) 47)
        (.word 0x7f60#64)) 2)
    -- Ts: [Ts, i, x]
    (.let_ "Ts" (tqSgnIR (.ofBits64 (.table "" T (.trunc (.iadd (v# 0) (.word 0#64)))))
        (.and (.bits64 (v# 1)) (.word wSgn64)))
    -- A: [A, Ts, i, x]
    (.let_ "A" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 2#64)))))
    -- r: [r, A, Ts, i, x]
    (.note (.rem "r = x - c, exact; tanh(c + r) = T + A n/(q + T n), tanh r ~ n/q") <|
    .let_ "r" (.sub64 (v# 3) (.ofBits64 (.or (.and (.bits64 (v# 3)) (.word 0xffff800000000000#64))
        (.word 0x0000400000000000#64))))
    -- w: [w, r, A, Ts, i, x]
    (.let_ "w" (.mul64 (v# 0) (v# 0))
    -- n: [n, w, r, A, Ts, i, x]
    (.let_ "n" (.mul64 (v# 1) (.fma64 (v# 0) (.f64 tqW1) (.f64 wOne64)))
      (.add64 (v# 4) (.div64 (.mul64 (v# 3) (v# 0))
        (.fma64 (v# 4) (v# 0) (.fma64 (v# 1) (.fma64 (v# 1) (.f64 tqW2) (.f64 tqW3)) (.f64 wOne64)))))))))))
    (slow.far slowName (v# 0))⟩

theorem tanhP2TabFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String)
    (x : Binary64) : (tanhP2TabFn T slow slowName name).run x =
      quickShellF wQuickLoT wWideHiT (t2F T) slow.run x := by
  unfold tanhP2TabFn quickShellIR quickShellF Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

end Mathri.Sinh
