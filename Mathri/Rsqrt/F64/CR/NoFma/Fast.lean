/-
The fast path of `mathri_rsqrt_cr` without FMA, in round-to-nearest, on every positive normal `x`: the kernel
of `NoFma/Ker.lean` on `y = x·4^-i` in `[1/2, 2)`, and

    (p + tl)·2^-i                                       (the exponent added to the word)

unless `tl` fails the test of the program with FMA (`fCold`): then, in the directed modes and on every other
input, the integer program. Scaling costs four steps on words, and leaves only subnormal `x` to the cold call.
`rsFastNF` is the model.
-/
module

public import Mathri.Rsqrt.F64.NoFma.Ker

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The model in the mode `m`. -/
noncomputable def rsFastNF (m : Mode) (x : Binary64) : Binary64 :=
  if m = .nearest then
    if nRange (bits64 x) then
      if fCold (nTl (yW (bits64 x))) then rsF m x
      else addExp (fP (yW (bits64 x)) + nTl (yW (bits64 x))) (kW (bits64 x))
    else rsF m x
  else rsF m x

/-- The test and the result in the context `[k, y, w, x]`. -/
def crKerNIR : Exp [.u64, .f64, .u64, .f64] .f64 :=
  -- [tl, dl, sg, pl, ph, sl, sh, p, s, t, k, y, w, x]
  nKerIR (.note (.rem "tl near a multiple of 2^49 (rounding boundary): cold call, else p + tl, scaled") <|
   .ite (.expect (.ult (.and (.iadd (.bits64 (v# 0)) (.word 1024#64)) (.word 0x1ffffffffffff#64))
      (.word 2048#64)) false)
    (slowIR (v# 13))
    (.ofBits64 (.iadd (.bits64 (.add64 (v# 7) (v# 0))) (v# 10))))

/-- The program. -/
def rsFastNIR : Exp [.f64] .f64 :=
  .note (.rem "Fast path for positive normal x in round-to-nearest; else the integer program") <|
  .ite (.expect .isRn true) (nScaleIR crKerNIR (slowIR (v# 1))) (dirIR (v# 0))

/-- The program. -/
def fastNFn : Fn1D := ⟨"mathri_rsqrt_cr", rsFastNIR⟩

private theorem slow_evalM (m : Mode) (x : Binary64) :
    rsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = rsF m x := fn_runM m x

private theorem ker_evalM (k w : BitVec 64) (y x : Binary64) :
    crKerNIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons k (.cons y (.cons w (.cons x .nil)))) =
      if fCold (nTl y) then rsF .nearest x else addExp (fP y + nTl y) k := by
  unfold crKerNIR nKerIR dkHIR slowIR
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  exact if_congr Iff.rfl (slow_evalM _ x) rfl

/-- **The program in the mode `m` is its model.** -/
theorem fastNFn_runM (m : Mode) (x : Binary64) : fastNFn.runM m x = rsFastNF m x := by
  unfold fastNFn Fn1D.runM rsFastNIR rsFastNF
  simp only [Exp.evalM, decide_eq_true_eq]
  refine if_ctx_congr Iff.rfl (fun hm => ?_) (fun _ => ?_)
  · subst hm
    unfold nScaleIR
    simp only [Exp.evalM, Env.get, ker_evalM, decide_eq_true_eq]
    refine if_congr Iff.rfl rfl ?_
    unfold slowIR
    simp only [Exp.evalM, Env.get, Env.pushT]
    exact slow_evalM _ x
  · unfold dirIR
    simp only [Exp.evalM, Env.get, Env.pushT]
    exact slow_evalM m x

end Mathri.Rsqrt.F64
