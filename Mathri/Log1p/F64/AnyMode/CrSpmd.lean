/-
The SPMD form of the first try of `mathri_log1p_cr` in the directed modes (`Mathri.Log1p.AnyMode.crAllFn`): the result of
a tiny `x`, three operations, is selected at the end, and its lane runs the kernel for nothing, as in
`Mathri.Log1p.F64.Spmd.Fn`. Of two lanes one is mostly tiny on inputs of every magnitude, and a branch around the kernel
would be mispredicted whenever both are. The program computes what `crAllFn` does.
-/
module

public import Mathri.Log1p.F64.AnyMode.CrAll

@[expose] public section

namespace Mathri.Log1p.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log1p.AnyMode.NoFma (LPN tinyCrIR bigIR crEndIR)

/-- The test of the kernel, `2^-8 ≤ |x| < 2^1000` and `x > -1`, or `|x| < 2^-56`; `u ? n : u` is the "and", `d ? d : t`
the "or", which keep the masks at the width of a lane. -/
def crDomSIR : Exp [.f64] .bool :=
  .let_ "t" (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpTiny)) <|
  .let_ "u" (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wLpSmall))
    (.word (wLpBig - wLpSmall))) <|
  .let_ "n" (.ult (.bits64 (v# 2)) (.word 0xbff0000000000000#64)) <|
  .let_ "d" (.ite (v# 1) (v# 0) (v# 1)) <|
  .ite (v# 0) (v# 0) (v# 3)

/-- `crAllFn` in base `e`, the tiny `x` selected at the end. -/
def crAllSFn (A : LPArgs) (N : LPN) (name : String) : Fn1D :=
  ⟨name, .note (.rem "In the current rounding mode; NaN (undecided) on x <= -1 and where the test fails.") <|
    .let_ "r" (.ite (.expect crDomSIR true) (lpBigIR A)
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpSmall))
        (lpSmallIR A)
        (.ite (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64))
          (bigIR N id (crEndIR N))
          (.ofBits64 (.word 0x7ff8000000000000#64))))) <|
    .note (.rem "\n|x| < 2^-56, whose lane ran the kernel for nothing: log1p(x) is just below x: one step down from") <|
    .note (.rem "2^200 x, scaled back.") <|
    .let_ "s" (.mul64 (.sub64 (.mul64 (v# 1) (.f64 wLpUp)) (.f64 0x0010000000000000)) (.f64 wLpDown)) <|
    .ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)) (.word wLpTiny)) (v# 0) (v# 1)⟩

private theorem dom_or {t u n : Prop} [Decidable t] [Decidable u] [Decidable n] (ht : ¬ t) :
    ((if (if u then decide n else decide u) = true then (if u then decide n else decide u) else decide t) = true) ↔
      u ∧ n := by
  by_cases hu : u <;> by_cases hn : n <;> simp [hu, hn, ht]

/-- `|x| - 2^-8 < 2^1000 - 2^-8` on the words. -/
private theorem off_iff (a : BitVec 64) :
    (a - wLpSmall).toNat < (wLpBig - wLpSmall).toNat ↔ ¬ a.toNat < wLpSmall.toNat ∧ a.toNat < wLpBig.toNat := by
  unfold wLpBig wLpSmall
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The same function**, in every mode. -/
theorem crAllSFn_runM (A : LPArgs) {N : LPN} (he : N.e = true) (m : Mode) (name : String) (x : Binary64) :
    (crAllSFn A N name).runM m x = (crAllFn A N name).runM m x := by
  unfold Fn1D.runM crAllSFn crAllFn crDomSIR tinyCrIR
  simp only [he, ↓reduceIte, Exp.evalM, Env.get, decide_eq_true_eq]
  generalize (lpBigIR A).evalM m _ _ = B
  generalize (lpSmallIR A).evalM m _ _ = S
  generalize (bigIR N id (crEndIR N)).evalM m _ _ = H
  by_cases ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wLpTiny.toNat
  · simp only [ht, ↓reduceIte]
  · simp only [dom_or ht, off_iff]
    simp only [ht, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; tauto)

end Mathri.Log1p.AnyMode
