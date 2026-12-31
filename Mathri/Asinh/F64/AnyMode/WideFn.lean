/-
Use one call to the logarithm for a vector that straddles 2^25. Above
that threshold the input is doubled exactly and the correction is zero.
-/
module

public import Mathri.Asinh.F64.AnyMode.AcoshFn
public import Mathri.Asinh.F64.AnyMode.AsinhFn
public import Mathri.Asinh.F64.AnyMode.WideLog
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- In the middle take the compensated reduction. Past 2^25 use (c, th) = (0, 2a).
The caller has checked that a is positive and below 2^1023. -/
def wideKerIR (quick : Bool) (W : L64Words) {Γ : List Ty} (T : Exp (.f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: Γ) .f64 :=
  .note (.rem "log(th) + c in the current rounding mode. For a >= 2^25, th = 2a and c = 0.") <|
  .unpack (names := ["c", "th"])
    (.ite (.ult (.bits64 (v# 0)) (.word wBig))
      (.unpack (names := ["tl", "th"]) T
        (.tcons (.div64 (v# 1) (v# 0)) (.tcons (v# 0) .tnil)))
      (.tcons (.f64 0) (.tcons (.add64 (v# 0) (v# 0)) .tnil)))
    (lnSumMIR quick W)

/-- The guarded asinh entry. -/
def wideAsFn (quick : Bool) (W : L64Words) (name : String) : Fn1D :=
  ⟨name, .let_ "ux" (.bits64 (v# 0))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
      (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0)) (wideKerIR quick W (asinhTIR false))))
        (.and (v# 1) (.word 0x8000000000000000#64))))))⟩

/-- The guarded acosh entry. Accept the single word range 1 < x < 2^1023. -/
def wideAcFn (W : L64Words) (name : String) : Fn1D :=
  ⟨name, .let_ "ux" (.bits64 (v# 0))
    (.ite (.ult (.isub (v# 0) (.word 0x3ff0000000000001#64)) (.word 0x3fefffffffffffff#64))
      (.let_ "x" (v# 1) (wideKerIR false W (acoshTIR false)))
      (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64)) (.f64 0)
        (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))⟩

noncomputable def wideAsF (quick : Bool) (m : Mode) (W : L64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3e50000000000000 then x
  else a64Sgn (if (absW x).toNat < wBig.toNat then asmSum quick m W (d64 (absW x).toNat)
    else wideLog quick m W (d64 (absW x).toNat)) x

noncomputable def wideAcF (m : Mode) (W : L64Words) (x : Binary64) : Binary64 :=
  if (bits64 x).toNat < wBig.toNat then acmF m W x
  else if (bits64 x).toNat < 0x7fe0000000000000 then wideLog false m W x
  else d64 0x7ff8000000000000

private theorem wideAsIR_eval (quick : Bool) (W : L64Words) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) :
    (wideKerIR quick W (asinhTIR false)).evalM m pool (.cons a ρ) =
      if (bits64 a).toNat < wBig.toNat then asmSum quick m W a else wideLog quick m W a := by
  by_cases ha : (bits64 a).toNat < wBig.toNat <;>
    simp only [wideKerIR, Exp.evalM, Env.get, show BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
      bits64 a from rfl, decide_eq_true_eq, ha, ↓reduceIte, Env.pushT, List.reverseAux, lnSumMIR_evalM]
  · unfold asmSum asmT asmOne asinhTIR fmsNIR resNIR
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  · rfl

private theorem wideAcIR_eval (W : L64Words) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) :
    (wideKerIR false W (acoshTIR false)).evalM m pool (.cons a ρ) =
      if (bits64 a).toNat < wBig.toNat then acmK m W a else wideLog false m W a := by
  by_cases ha : (bits64 a).toNat < wBig.toNat <;>
    simp only [wideKerIR, Exp.evalM, Env.get, show BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
      bits64 a from rfl, decide_eq_true_eq, ha, ↓reduceIte, Env.pushT, List.reverseAux, lnSumMIR_evalM]
  · unfold acmK lnAddM acmT acmR acmTwo acoshTIR fmsNIR resNIR
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  · rfl

theorem wideAsFn_runM (quick : Bool) (W : L64Words) (name : String) (m : Mode) (x : Binary64) :
    (wideAsFn quick W name).runM m x = wideAsF quick m W x := by
  have e : bits64 (d64 (absW x).toNat) = absW x := by
    unfold bits64 d64
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [wideAsFn, Fn1D.runM, Exp.evalM, Env.get, wideAsIR_eval, decide_eq_true_eq]
  change (if (absW x).toNat < 0x3e50000000000000 then x else
    a64Sgn (if (bits64 (d64 (absW x).toNat)).toNat < wBig.toNat then
      asmSum quick m W (d64 (absW x).toNat) else wideLog quick m W (d64 (absW x).toNat)) x) = _
  rw [e, wideAsF]

theorem wideAcFn_runM (W : L64Words) (name : String) (m : Mode) (x : Binary64) :
    (wideAcFn W name).runM m x = wideAcF m W x := by
  have tst : ((bits64 x - 0x3ff0000000000001#64).toNat < (0x3fefffffffffffff#64).toNat) ↔
      0x3ff0000000000001 ≤ (bits64 x).toNat ∧ (bits64 x).toNat < 0x7fe0000000000000 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]; omega
  have eq : (bits64 x = 0x3ff0000000000000#64) ↔
      (bits64 x).toNat = 0x3ff0000000000000 := by rw [← BitVec.toNat_inj]; rfl
  simp only [wideAcFn, Fn1D.runM, Exp.evalM, Env.get, wideAcIR_eval,
    show BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = bits64 x from rfl,
    decide_eq_true_eq, tst, eq]
  unfold wideAcF acmF
  have : wBig.toNat = 0x4180000000000000 := rfl
  split_ifs <;> first | rfl | omega

end Mathri.Asinh
