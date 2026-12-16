/-
The two paths of the binary32 `tan`, `sin` and `cos` programs that reduce with `tfRedM` below
`2^20` and with the 128-bit Payne–Hanek reduction `crPHFM` above, for any kernel `q` that reads the
index at variable 0 and `t` at variable 1 (`fastIRK`, `slowIRK`):

* `mathri_tanf_p0` with the table kernel (`Mathri.Tan.tfFnG`) and its FMA-free program without
  tables (`Mathri.Tan.nfFn`);
* the FMA-free SPMD programs of `sinf` and `cosf` (`Mathri.Sin.nsFn`, `Mathri.Sin.ncFn`).

The Payne–Hanek path reduces `|x|`; with `neg` it negates the kernel's value for negative `x` (an
odd function), without it returns the value as it is (`cos`).
-/
module

public import Mathri.Sin.F32.AnyMode.Slow
public import Mathri.Sin.F32.CR.Fn
public import Mathri.Tan.F32.AnyMode.Red

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The fast path, in the context `[ax, ux, x]`, with the reduction `tfRedM` and the kernel `q`. -/
def fastIRK (q : (Γ : List Ty) → Exp (.u32 :: .f64 :: Γ) .f64) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ (.ext (v# 2))
  (.let_ (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC30))
  (.let_ (.shr (.iadd (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
  (.let_ (.add64 (.sub64 (.mul64 (v# 2) (.f64 wMHI)) (.cvt64 (.isub (v# 0) (.word 0x20000000#64))))
    (.mul64 (v# 2) (.f64 wMLO)))
  (.let_ (.trunc (v# 1))
    (q _)))))

theorem fastIRK_evalM (m : Mode) (q : (Γ : List Ty) → Exp (.u32 :: .f64 :: Γ) .f64)
    (qM : Binary64 → BitVec 32 → Binary64)
    (hq : ∀ (Γ : List Ty) (ρ : Env Γ) (i : BitVec 32) (t : Binary64),
      (q Γ).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons t ρ)) = qM t i)
    (ax ux : BitVec 32) (x : Binary32) :
    (fastIRK q).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) = qM (tfRedM m x).1 (tfRedM m x).2 := by
  simp only [fastIRK, Exp.evalM, Env.get, hq]
  rfl

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`, with the kernel `q`; with `neg`,
negated for negative `x`. -/
def slowIRK (W : CRWords) (neg : Bool) (q : (Γ : List Ty) → Exp (.u32 :: .f64 :: Γ) .f64) :
    Exp [.u32, .u32, .f32] .f64 :=
  .let_ (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.let_ (.imul (v# 1) (.table W.T3 (v# 0)))
  (.let_ (.iadd (.imul (v# 2) (.table W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.imul (v# 3) (.table W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.imul (v# 4)
      (.table W.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.let_ (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.let_ (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ (.and (v# 3) (.word 0xff#64))
  (.let_ (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.let_ (.trunc (.shr (v# 3) 56))
  -- q: context [i, t, lb, rem, r, flo, fhi, P0, P1, P2, P3, b, m, ax, ux, x]
  (.let_ (q _)
    (if neg then
      .ite (.lt (v# 16)
        (.f32 0))
      (.neg64 (v# 0)) (v# 0)
    else v# 0))))))))))))))

theorem slowIRK_evalM (m : Mode) (W : CRWords) (neg : Bool)
    (q : (Γ : List Ty) → Exp (.u32 :: .f64 :: Γ) .f64) (qM : Binary64 → BitVec 32 → Binary64)
    (hq : ∀ (Γ : List Ty) (ρ : Env Γ) (i : BitVec 32) (t : Binary64),
      (q Γ).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons t ρ)) = qM t i)
    (ax ux : BitVec 32) (x : Binary32) :
    (slowIRK W neg q).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ax (.cons ux (.cons x .nil))) =
      if neg = true ∧ x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -qM (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2
      else
        qM (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).1 (crPHFM m W.T0 W.T1 W.T2 W.T3 ux).2 := by
  cases neg
  · simp only [slowIRK, Exp.evalM, Env.get, hq, Bool.false_eq_true, false_and, ite_false]
    rfl
  · simp only [slowIRK, Exp.evalM, Env.get, hq, decide_eq_true_eq, true_and, ite_true]
    rfl

end Mathri.Tan
