/-
The fast path of `mathri_rsqrt_in` without FMA, in round-to-nearest, on every positive normal `x`: that of
`IN/Quick.lean` with the kernel of `NoFma/Ker.lean`, whose `tl` keeps the same bounds (`nfma_err`).
-/
module

public import Mathri.Rsqrt.F64.IN.Quick
public import Mathri.Rsqrt.F64.NoFma.Ker
import Mathri.Rsqrt.F64.NoFma.KerErr

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The kernel and the test in the context `[k, y, w, x]`. -/
def inKerNIR (slow : Fn1DI) (slowName : String) : Exp [.u64, .f64, .u64, .f64] (.tup [.f64, .f64]) :=
  -- [tl, dl, sg, pl, ph, sl, sh, p, s, t, k, y, w, x]
  nKerIR
  -- e: [e, tl, dl, sg, pl, ph, sl, sh, p, s, t, k, …]
  (.let_ "e" (.note (.rem "\nlo, hi = p + (tl -+ e), scaled: they enclose 1/sqrt(x) if they are neighbours.") <|
      nbrHalfIR wNbrR (v# 7))
  -- lo: [lo, e, tl, dl, sg, pl, ph, sl, sh, p, s, t, k, …]
  (.let_ "lo" (.ofBits64 (.iadd (.bits64 (.add64 (v# 8) (.sub64 (v# 1) (v# 0)))) (v# 11)))
  -- hi: [hi, lo, e, tl, dl, sg, pl, ph, sl, sh, p, s, t, k, y, w, x]
  (.let_ "hi" (.ofBits64 (.iadd (.bits64 (.add64 (v# 9) (.add64 (v# 2) (v# 1)))) (v# 12)))
    (nbrEndSIR (slow.cold slowName (v# 16))))))

/-- The program. -/
def fastInNFn (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, .note (.rem "Fast path for positive normal x; else the integer program.") <|
    nScaleIR (inKerNIR slow slowName) (slow.cold slowName (v# 1))⟩

private theorem inKerN_eval (slow : Fn1DI) (slowName : String) (k w : BitVec 64) (y x : Binary64) :
    (inKerNIR slow slowName).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons k (.cons y (.cons w (.cons x .nil)))) =
      ((nbrSelS (addExp (yEnds nTl y).1 k, addExp (yEnds nTl y).2 k) (slow.run x)).1,
        (nbrSelS (addExp (yEnds nTl y).1 k, addExp (yEnds nTl y).2 k) (slow.run x)).2, ()) := by
  unfold inKerNIR nKerIR dkHIR nbrHalfIR
  simp only [Exp.evalP, Env.get]
  rw [nbrEndSIR_eval (z := slow.run x) _ _ _ rfl]
  rfl

private theorem pair_eta (p : Binary64 × Binary64) :
    (((p.1, p.2, ()) : Binary64 × Binary64 × Unit).1, ((p.1, p.2, ()) : Binary64 × Binary64 × Unit).2.1) =
      p := rfl

theorem fastInNFn_run (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (fastInNFn slow slowName name).run x = fastInF nTl slow.run x := by
  unfold fastInNFn nScaleIR fastInF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, inKerN_eval, decide_eq_true_eq]
  by_cases h : nRange (bits64 x)
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h)]
    unfold yW kW bits64
    exact pair_eta _
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- **The fast path encloses strictly**, given a slow path that does. -/
theorem fastInNFn_spec {slow : Fn1DI} (hS : RsqrtSpec64In slow.run) (slowName name : String) :
    RsqrtSpec64In (fastInNFn slow slowName name).run := by
  rw [show (fastInNFn slow slowName name).run = fastInF nTl slow.run from
    funext (fastInNFn_run slow slowName name)]
  exact fastInF_spec (fun _ fy h1 h2 => nfma_err fy h1 h2) hS

end Mathri.Rsqrt.F64
