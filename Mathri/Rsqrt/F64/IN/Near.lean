/-
The fast path of `mathri_rsqrt_in` with FMA in round-to-nearest, on every positive normal `x`: the kernel of
`mathri_rsqrt_cr` (`Mathri.Rsqrt.F64.fastLetsIR`) and the neighbour test of `IN/Quick.lean`. The other modes run
`IN/Wide.lean`, whose one rounding and word arithmetic cost more here on x86.
-/
module

public import Mathri.Rsqrt.F64.IN.Quick
import Mathri.Rsqrt.F64.CR.FastErr
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel and the test in the context `[k, y, w, x]`. -/
def inKerIR (slow : Fn1DI) (slowName : String) : Exp [.u64, .f64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- [tl, q, p, s, t, k, y, w, x]
  .note (.rem "\nThe kernel of rsqrt_cr, on y in the place of x.") <|
  fastLetsIR
  -- e: [e, tl, q, p, s, t, k, …]
  (.let_ "e" (.note (.rem "\nlo, hi = p + (tl -+ e), scaled: they enclose 1/sqrt(x) if they are neighbours.") <|
      nbrHalfIR wNbrR (v# 2))
  -- lo: [lo, e, tl, q, p, s, t, k, …]
  (.let_ "lo" (.ofBits64 (.iadd (.bits64 (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))) (v# 6)))
  -- hi: [hi, lo, e, tl, q, p, s, t, k, y, w, x]
  (.let_ "hi" (.ofBits64 (.iadd (.bits64 (.add64 (v# 4) (.add64 (v# 2) (v# 1)))) (v# 7)))
    (nbrEndSIR (slow.cold slowName (v# 11))))))

/-- The program. -/
def fastInFn (slow : Fn1DI) (slowName name : String) : Fn1DI := ⟨name,
  -- w: [w, x]
  .note (.rem "Fast path for positive normal x; else the integer program.") <|
  .let_ "w" (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    -- y: [y, w, x]
    (.note (.rem "y = x*4^-i in [1/2, 2); k = -i in the exponent field, added to the result") <|
     .let_ "y" (.ofBits64 (.or (.and (v# 0) (.word 0x001fffffffffffff#64)) (.word 0x3fe0000000000000#64)))
    -- k: [k, y, w, x]
    (.let_ "k" (.isub (.word 0x1ff0000000000000#64) (.shr (.and (v# 1) (.word 0x7fe0000000000000#64)) 1))
      (inKerIR slow slowName)))
    (slow.cold slowName (v# 1)))⟩

private theorem inKer_eval (slow : Fn1DI) (slowName : String) (k w : BitVec 64) (y x : Binary64) :
    (inKerIR slow slowName).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons k (.cons y (.cons w (.cons x .nil)))) =
      ((nbrSelS (addExp (yEnds fTl y).1 k, addExp (yEnds fTl y).2 k) (slow.run x)).1,
        (nbrSelS (addExp (yEnds fTl y).1 k, addExp (yEnds fTl y).2 k) (slow.run x)).2, ()) := by
  unfold inKerIR fastLetsIR nbrHalfIR
  simp only [Exp.evalP, Env.get]
  rw [nbrEndSIR_eval (z := slow.run x) _ _ _ rfl]
  rfl

private theorem pair_eta (p : Binary64 × Binary64) :
    (((p.1, p.2, ()) : Binary64 × Binary64 × Unit).1, ((p.1, p.2, ()) : Binary64 × Binary64 × Unit).2.1) =
      p := rfl

theorem fastInFn_run (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (fastInFn slow slowName name).run x = fastInF fTl slow.run x := by
  unfold fastInFn fastInF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, inKer_eval, decide_eq_true_eq]
  by_cases h : nRange (bits64 x)
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h)]
    unfold yW kW bits64
    exact pair_eta _
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- **The fast path encloses strictly**, given a slow path that does. -/
theorem fastInFn_spec {slow : Fn1DI} (hS : RsqrtSpec64In slow.run) (slowName name : String) :
    RsqrtSpec64In (fastInFn slow slowName name).run := by
  rw [show (fastInFn slow slowName name).run = fastInF fTl slow.run from
    funext (fastInFn_run slow slowName name)]
  exact fastInF_spec (fun y fy h1 h2 => fast_err fy
    ((show (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 by norm_num).trans h1)
    (h2.trans (show (2 : ℝ) ≤ 2 ^ (1000 : ℤ) by norm_num))) hS

end Mathri.Rsqrt.F64
