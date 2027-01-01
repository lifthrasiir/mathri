/-
The faithful binary64 `sincos` with FMA: the short path of `Mathri.Sin.F64.P0.SinCos` for
`2^-26 ≤ |x| < 2^20`, and for any other input one program of both results (`Mathri.Sin.ahSinCosFn`), with one
reduction and one pair of polynomials, in place of a whole sine and a whole cosine.
-/
module

public import Mathri.Sin.F64.P0.SinCos
public import Mathri.Sin.F64.AnyMode.SinCos

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option maxRecDepth 20000

/-- The program, `slow` that of the other inputs, printed as `sname`. -/
def sinCosPairFn (name : String) (ws : List (BitVec 64)) (sname : String) (slow : Fn1DI) : Fn1DI := ⟨name,
  .note (.rem "One short path for 2^-26 <= |x| < 2^20, another program for any other x.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x3e50000000000000#64)) (.word (wShHi - 0x3e50000000000000#64))) true)
    (.note (.rem "kf = round(x*128/pi), its low bits in kf0; rh = x - kf*P1, exactly, P1 the head of pi/128.") <|
     .let_ "kf0" (.fma64 (v# 1) (.f64 wMK) (.f64 wC))
    (.let_ "i" (.trunc (.bits64 (v# 0)))
    (.let_ "kf" (.sub64 (v# 1) (.f64 wC))
    (.let_ "rh" (.fma64 (v# 0) (.f64 wNP1) (v# 4)) (sinCosKerIR ws)))))
    (.call (ps := [.f64]) sname .dontCare slow.body (.tcons (v# 1) .tnil) (params := ["x"])))⟩

private theorem run2 (f : Fn1DI) (x : Binary64) :
    f.run x = ((f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
      (f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := (rfl)

theorem sinCosPairFn_run (name : String) (ws : List (BitVec 64)) (sname : String) (slow : Fn1DI) (x : Binary64) :
    (sinCosPairFn name ws sname slow).run x =
      sinCosF ws (fun x => (slow.run x).1) (fun x => (slow.run x).2) x := by
  rw [sinCosPairFn, run2, sinCosF, shF, shF, shKF, shKF, run2]
  simp only [sinCosKerIR, Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  split_ifs
  · simp only [shRed, sh0Ker, cosKer, sh0P, sh0Row, shWord, shRH, BitVec.add_zero]
  · rfl

end Mathri.Sin
