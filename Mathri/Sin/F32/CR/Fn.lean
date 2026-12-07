/-
The correctly rounded binary32 `sin` as a MathriIR program, and its Lean model.

    ux = bits(x); ax = ux & 0x7fffffff
    ax not finite       → NaN
    |x| < 2^-12         → x                        (`roundAt_sin_tiny`)
    ax listed in `ex`   → the listed word, with the sign of x
    |x| < 2^20          → rnd(kernel(t, K mod 256)) of the fast reduction (`crRed_spec`)
    otherwise           → ±rnd(kernel(t, K mod 256)) of the 128-bit Payne–Hanek reduction of |x|

The kernel is `crKF` on the table entries `SN[i]`, `CS[i]`.
-/
import Mathri.Sin.F32.CR.Core
import Mathri.Sin.F32.CR.Fast
import Mathri.Sin.F32.CR.Slow
import Mathri.Sin.F32.CR.Tiny
import Mathri.F64.Cvt
import Mathri.IR

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of an instance. -/
structure CRWords where
  wD0 : Nat
  wD1 : Nat
  wS0 : Nat
  wS1 : Nat
  /-- The values of the coefficient words. -/
  qD0 : ℚ
  qD1 : ℚ
  qS0 : ℚ
  qS1 : ℚ
  SN : List (BitVec 64)
  CS : List (BitVec 64)
  T0 : List (BitVec 64)
  T1 : List (BitVec 64)
  T2 : List (BitVec 64)
  T3 : List (BitVec 64)
  /-- The exceptions: `(|x|, RN(sin |x|))` as words. -/
  ex : List (BitVec 32 × BitVec 32)

/-! ## The Lean model -/

/-- The kernel at the table entry `i`. -/
def crKerF (W : CRWords) (t : Binary64) (i : BitVec 32) : Binary64 :=
  crKF (ExecFloat.Binary.ofNatBits W.wD0) (ExecFloat.Binary.ofNatBits W.wD1)
    (ExecFloat.Binary.ofNatBits W.wS0) (ExecFloat.Binary.ofNatBits W.wS1)
    (ExecFloat.Binary.ofNatBits (W.SN.getD (i.toNat % W.SN.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (W.CS.getD (i.toNat % W.CS.length) 0).toNat) t

/-- The two reductions and the kernel. -/
def crMainF (W : CRWords) (x : Binary32) (ux : BitVec 32) : Binary32 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    rndF (crKerF W (crRedF x).1
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32))
  else
    if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
      -rndF (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2)
    else
      rndF (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2)

/-- The exceptions, in front of `d`. -/
def crExF : List (BitVec 32 × BitVec 32) → BitVec 32 → BitVec 32 → Binary32 → Binary32
  | [], _, _, d => d
  | (w, y) :: l, ux, ax, d =>
    if (ax ^^^ w).toNat < (1#32).toNat then
      ExecFloat.Binary.ofNatBits ((ux &&& 0x80000000#32) ^^^ y).toNat
    else crExF l ux ax d

/-- The whole function. -/
def crSinF (W : CRWords) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32) then x
    else
      crExF W.ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
        (crMainF W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The kernel, with the index at variable 0 and `t` at variable 1. -/
def crKerIR {Γ : List Ty} (W : CRWords) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ (.ofBits64 (.table W.SN (.var .zero)))
  (.let_ (.ofBits64 (.table W.CS (.var (.succ .zero))))
  (.let_ (.mul64 (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ .zero)))))
  (.let_ (.mul64 (.var (.succ .zero)) (.var (.succ (.succ (.succ (.succ .zero))))))
  (.let_ (.add64 (.f64 W.wD0) (.mul64 (.f64 W.wD1) (.var (.succ .zero))))
  (.let_ (.add64 (.f64 W.wS0) (.mul64 (.f64 W.wS1) (.var (.succ (.succ .zero)))))
    (.add64
      (.add64 (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.mul64 (.mul64 (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
          (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
      (.add64 (.var (.succ (.succ .zero)))
        (.mul64 (.mul64 (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero)))))
          (.var .zero)))))))))

theorem crKerIR_eval {Γ : List Ty} (pool : Nat → Binary32) (W : CRWords) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ) :
    (crKerIR W).evalP pool (.cons i (.cons t ρ)) = crKerF W t i := by
  simp only [crKerIR, Exp.evalP, Env.get, crKerF, crKF]

/-- The fast path, in the context `[ax, ux, x]`. -/
def crFastIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
  .let_ (.ext (.var (.succ (.succ .zero))))
  (.let_ (.add64 (.mul64 (.var .zero) (.f64 wMK)) (.f64 wC))
  (.let_ (.add64 (.sub64 (.mul64 (.var (.succ .zero)) (.f64 wMHI)) (.sub64 (.var .zero) (.f64 wC)))
    (.mul64 (.var (.succ .zero)) (.f64 wMLO)))
  (.let_ (.trunc (.bits64 (.var (.succ .zero))))
    (.rnd (crKerIR W)))))

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`. -/
def crSlowIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
  -- m, b
  .let_ (.zext (.iadd (.and (.var (.succ .zero)) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ (.and (.shr (.var (.succ (.succ .zero))) 23) (.word 0xff#32))
  -- P3, P2, P1, P0: context [b, m, ...] then [P3, b, m, ...] and so on
  (.let_ (.imul (.var (.succ .zero)) (.table W.T3 (.var .zero)))
  (.let_ (.iadd (.imul (.var (.succ (.succ .zero))) (.table W.T2 (.var (.succ .zero))))
    (.shr (.var .zero) 32))
  (.let_ (.iadd (.imul (.var (.succ (.succ (.succ .zero)))) (.table W.T1 (.var (.succ (.succ .zero)))))
    (.shr (.var .zero) 32))
  (.let_ (.iadd (.imul (.var (.succ (.succ (.succ (.succ .zero)))))
      (.table W.T0 (.var (.succ (.succ (.succ .zero))))))
    (.shr (.var .zero) 32))
  -- fhi, flo: context [P0, P1, P2, P3, b, m, ax, ux, x]
  (.let_ (.iadd (.shl (.var .zero) 32) (.and (.var (.succ .zero)) (.word 0xffffffff#64)))
  (.let_ (.iadd (.shl (.and (.var (.succ (.succ (.succ .zero)))) (.word 0xffffffff#64)) 32)
    (.and (.var (.succ (.succ (.succ (.succ .zero))))) (.word 0xffffffff#64)))
  -- r, rem, lb: context [flo, fhi, ...]
  (.let_ (.iadd (.var (.succ .zero)) (.word 0x80000000000000#64))
  (.let_ (.isub (.and (.var .zero) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ (.and (.var (.succ (.succ (.succ .zero)))) (.word 0xff#64))
  -- t, i: context [lb, rem, r, flo, fhi, ...]
  (.let_ (.add64
      (.mul64 (.cvt64 (.isub (.var (.succ .zero)) (.var .zero))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (.var .zero) 45) (.shr (.var (.succ (.succ (.succ .zero)))) 19)))
        (.f64 w2m101)))
  (.let_ (.trunc (.shr (.var (.succ (.succ (.succ .zero)))) 56))
  -- y: context [i, t, lb, rem, r, flo, fhi, P0, P1, P2, P3, b, m, ax, ux, x]
  (.let_ (.rnd (crKerIR W))
    (.ite (.lt (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
        (.f32 0))
      (.neg (.var .zero)) (.var .zero)))))))))))))))

/-- The exceptions in front of `d`, in the context `[ax, ux, x]`. -/
def crExIR : List (BitVec 32 × BitVec 32) → Exp [.u32, .u32, .f32] .f32 →
    Exp [.u32, .u32, .f32] .f32
  | [], d => d
  | (w, y) :: l, d =>
    .ite (.ult (.xor (.var .zero) (.word w)) (.word 1#32))
      (.ofBits (.xor (.and (.var (.succ .zero)) (.word 0x80000000#32)) (.word y)))
      (crExIR l d)

/-- The whole program. -/
def crIR (W : CRWords) : Exp [.f32] .f32 :=
  .let_ (.bits (.var .zero))
  (.let_ (.and (.var .zero) (.word 0x7fffffff#32))
    (.ite (.ult (.var .zero) (.word 0x7f800000#32))
      (.ite (.lt (.abs (.var (.succ (.succ .zero)))) (.f32 0x39800000)) (.var (.succ (.succ .zero)))
        (crExIR W.ex (.ite (.lt (.abs (.var (.succ (.succ .zero)))) (.f32 0x49800000))
          (crFastIR W) (crSlowIR W))))
      (.ofBits (.word 0x7fc00000#32))))

theorem crExIR_eval (pool : Nat → Binary32) (l : List (BitVec 32 × BitVec 32))
    (d : Exp [.u32, .u32, .f32] .f32) (ax ux : BitVec 32) (x : Binary32) :
    (crExIR l d).evalP pool (.cons ax (.cons ux (.cons x .nil))) =
      crExF l ux ax (d.evalP pool (.cons ax (.cons ux (.cons x .nil)))) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    simp only [crExIR, crExF, Exp.evalP, Env.get, decide_eq_true_eq, ih]

theorem crFastIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (crFastIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      rndF (crKerF W (crRedF x).1
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32)) := by
  simp only [crFastIR, Exp.evalP, Env.get, crKerIR_eval]
  rfl

theorem crSlowIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (crSlowIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then
        -rndF (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2)
      else
        rndF (crKerF W (crPHF W.T0 W.T1 W.T2 W.T3 ux).1 (crPHF W.T0 W.T1 W.T2 W.T3 ux).2) := by
  simp only [crSlowIR, Exp.evalP, Env.get, crKerIR_eval, decide_eq_true_eq]
  rfl

/-- The function an instance names. -/
def crFn (W : CRWords) (name : String) : Fn1 := ⟨name, crIR W⟩

theorem crFn_run (W : CRWords) (name : String) (x : Binary32) : (crFn W name).run x = crSinF W x := by
  unfold crFn Fn1.run Exp.eval crIR
  simp only [Exp.evalP, Env.get, crExIR_eval, decide_eq_true_eq, crFastIR_eval, crSlowIR_eval]
  unfold crSinF crMainF
  rfl

end Mathri.Sin
