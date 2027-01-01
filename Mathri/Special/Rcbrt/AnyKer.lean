/-
The kernel of `rcbrtf` and `rcbrt` in any rounding mode, with FMA or without, on the word of a normal
binary64 `x` (`Mathri.Special.Rcbrt.Kernel` is the one of round-to-nearest):

* `rV2M`: the same program with the quadratic, within `2^-25` of `1/∛x`, for binary32;
* `rPM`: the correction `P` of the sextic with `t` rounded once, also without FMA (`Mathri.Cbrt.F64.nTM`), so
  that `h + h·P` is a double-double within `2^-54` of `1/∛x`, for binary64, which `fixDD` ends.
-/
module

public import Mathri.Special.Rcbrt.Kernel
public import Mathri.F64.MulAddM
public import Mathri.F64.ModeOut
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Special.Rcbrt

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Cbrt (cbSig cbR)
open Mathri.Cbrt.F64 (wNeg1 dSigIR dRIR)

/-! ## The models -/

/-- `t` by one multiply-add. -/
def rTM (m : Mode) (b : Bool) (w : BitVec 64) : Binary64 := maM m b (cbSig w) (cbR w) (d64 wNeg1)

/-- The `P` of degree 2. -/
def p2M (m : Mode) (b : Bool) (t : Binary64) : Binary64 :=
  mul64M m t (maM m b (d64 Data.w2_2) t (d64 Data.w2_1))

/-- The kernel of degree 2. -/
def rV2M (m : Mode) (b : Bool) (w : BitVec 64) : Binary64 :=
  maM m b (rH w) (p2M m b (rTM m b w)) (rH w)

/-- The `P` of degree 6. -/
def p6M (m : Mode) (b : Bool) (t lam : Binary64) : Binary64 :=
  maM m b (mul64M m (mul64M m t t) (mul64M m t t))
    (maM m b (d64 Data.w6_6) (mul64M m t t) (maM m b (d64 Data.w6_5) t (d64 Data.w6_4)))
    (maM m b (mul64M m t t) (maM m b (d64 Data.w6_3) t (d64 Data.w6_2)) (maM m b (d64 Data.w6_1) t lam))

/-- `P` of the word `w`. -/
def rPM (m : Mode) (b : Bool) (w : BitVec 64) : Binary64 :=
  p6M m b (Mathri.Cbrt.F64.Directed.arg m b w) (rL w)

/-- The kernel of degree 6, ended by `fixDD`. -/
noncomputable def rV6M (m : Mode) (b : Bool) (w : BitVec 64) : Binary64 :=
  fixDD m (rH w) (mul64M m (rH w) (rPM m b w))

/-! ## The programs -/

/-- The quadratic kernel in the mode `m`. -/
theorem kerIR_evalM {Γ : List Ty} (m : Mode) (b : Bool) (w : BitVec 64) (ρ : Env Γ) :
    (kerIR b .d2).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (w &&& 0x7fffffffffffffff#64) (.cons w ρ)) = rV2M m b w := by
  unfold kerIR hLetsIR
  simp only [Exp.evalM, Env.get]
  cases b <;> rfl

/-- `P` in the context `[t2, t, …]`. -/
def p6IR {Γ : List Ty} (b : Bool) (lam : Exp (.f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "P ~= (1 + t)^(-1/3)*(1 + lam) - 1; h + h*P is the result within 2^-54.") <|
  maIR b (.mul64 (v# 0) (v# 0))
    (maIR b (.f64 Data.w6_6) (v# 0) (maIR b (.f64 Data.w6_5) (v# 1) (.f64 Data.w6_4)))
    (maIR b (v# 0) (maIR b (.f64 Data.w6_3) (v# 1) (.f64 Data.w6_2)) (maIR b (.f64 Data.w6_1) (v# 1) lam))

/-- The kernel of degree 6 in the context `[a, w, …]`, `w` the word of a normal `x` and `a` that of `|x|`. -/
def ker6IR {Γ : List Ty} (b : Bool) : Exp (.u64 :: .u64 :: Γ) .f64 :=
  hLetsIR <|
  if b then
    -- t: [t, h, 2n, j, k, E, a, w, …]
    .let_ "t" (.note (.rem "t = M*R[j] - 1, |t| <= 299/65536.") (.fma64 dSigIR dRIR (.f64 wNeg1)))
    (.let_ "t2" (.mul64 (v# 0) (v# 0))
    -- P: [P, t2, t, h, 2n, j, k, E, a, w, …]
    (.let_ "P" (p6IR b (.ofBits64 (.table "" Data.T (.trunc (.iadd (v# 3) (.word 1#64))))))
    (.let_ "h0" (v# 3) (.let_ "l" (.mul64 (v# 0) (v# 1)) fixDDIR))))
  else
    -- mh: [mh, h, 2n, j, k, E, a, w, …]
    .let_ "mh" (.note (.rem "t = M*R[j] - 1 = (mh*R[j] - 1) + (M - mh)*R[j], mh = M without its low 27 bits.") <|
      .ofBits64 (.or (.and (.shl (.shr (v# 6) 27) 27) (.word 0xfffffffffffff#64))
        (.word 0x3ff0000000000000#64)))
    -- r: [r, mh, h, 2n, j, k, E, a, w, …]
    (.let_ "r" (.ofBits64 (.table "" Mathri.Cbrt.Data.R (.trunc (v# 3))))
    -- t: [t, r, mh, h, 2n, j, k, E, a, w, …]
    (.let_ "t" (.add64 (.add64 (.mul64 (v# 1) (v# 0)) (.f64 wNeg1))
      (.mul64 (.sub64 (.ofBits64 (.or (.and (v# 8) (.word 0xfffffffffffff#64))
        (.word 0x3ff0000000000000#64))) (v# 1)) (v# 0)))
    (.let_ "t2" (.mul64 (v# 0) (v# 0))
    -- P: [P, t2, t, r, mh, h, 2n, j, k, E, a, w, …]
    (.let_ "P" (p6IR b (.ofBits64 (.table "" Data.T (.trunc (.iadd (v# 5) (.word 1#64))))))
    (.let_ "h0" (v# 5) (.let_ "l" (.mul64 (v# 0) (v# 1)) fixDDIR))))))

/-- The sextic kernel in the mode `m`. -/
theorem ker6IR_evalM {Γ : List Ty} (m : Mode) (b : Bool) (w : BitVec 64) (ρ : Env Γ) :
    (ker6IR b).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (w &&& 0x7fffffffffffffff#64) (.cons w ρ)) = rV6M m b w := by
  cases b <;>
    simp only [ker6IR, hLetsIR, p6IR, dSigIR, dRIR, Bool.false_eq_true, ite_false, ite_true, Exp.evalM,
      Env.get, fixDDIR_evalM] <;> rfl

end Mathri.Special.Rcbrt
