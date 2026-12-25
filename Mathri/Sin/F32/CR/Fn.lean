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
module

public import Mathri.Sin.F32.CR.Core
public import Mathri.Sin.F32.CR.Fast
public import Mathri.Sin.F32.CR.Slow
import Mathri.Sin.F32.CR.Tiny
public import Mathri.F64.Cvt
public import Mathri.IR
public import Mathri.IR.ExHash

@[expose] public section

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
    if ax = w then ExecFloat.Binary.ofNatBits ((ux &&& 0x80000000#32) ^^^ y).toNat
    else crExF l ux ax d

theorem crExF_look (l : List (BitVec 32 × BitVec 32)) (ux ax : BitVec 32) (d : Binary32) :
    crExF l ux ax d = match exLook l ax with
      | some y => ExecFloat.Binary.ofNatBits ((ux &&& 0x80000000#32) ^^^ y).toNat
      | none => d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    by_cases h : ax = w <;> simp [crExF, exLook, h, ih]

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
  .note (.rem "\nKernel: sin(2*pi*(i + t)/256) from tables, s = sin, c = cos * 2*pi/256 at i.") <|
  .let_ "s" (.ofBits64 (.table "" W.SN (v# 0)))
  (.let_ "c" (.ofBits64 (.table "" W.CS (v# 1)))
  (.let_ "t2" (.mul64 (v# 3) (v# 3))
  (.let_ "ct" (.mul64 (v# 1) (v# 4))
  (.note (.rem "cos(step*t) = 1 + t^2*pc, sin(step*t) = step*t*(1 + t^2*ps), step = 2*pi/256.") <|
  .let_ "pc" (.add64 (.f64 W.wD0) (.mul64 (.f64 W.wD1) (v# 1)))
  (.let_ "ps" (.add64 (.f64 W.wS0) (.mul64 (.f64 W.wS1) (v# 2)))
    (.add64
      (.add64 (v# 5)
        (.mul64 (.mul64 (v# 5)
          (v# 3)) (v# 1)))
      (.add64 (v# 2)
        (.mul64 (.mul64 (v# 2) (v# 3))
          (v# 0)))))))))

theorem crKerIR_eval {Γ : List Ty} (pool : Nat → Binary32) (W : CRWords) (i : BitVec 32)
    (t : Binary64) (ρ : Env Γ) :
    (crKerIR W).evalP pool (.cons i (.cons t ρ)) = crKerF W t i := by
  simp only [crKerIR, Exp.evalP, Env.get, crKerF, crKF]

/-- The fast path, in the context `[ax, ux, x]`. -/
def crFastIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
  .note (.rem "\nFast reduction (|x| < 2^20): x*128/pi = K + t; kf = x*128/pi + 1.5*2^52.") <|
  .let_ "xd" (.ext (v# 2))
  (.let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 wC))
  (.let_ "t" (.add64 (.sub64 (.mul64 (v# 1) (.f64 wMHI)) (.sub64 (v# 0) (.f64 wC)))
    (.mul64 (v# 1) (.f64 wMLO)))
  (.note (.rem "The low bits of kf hold K; the table index is K mod 256.") <|
  .let_ "i" (.trunc (.bits64 (v# 1)))
    (.rnd (crKerIR W)))))

/-- The 128-bit Payne–Hanek path, in the context `[ax, ux, x]`. -/
def crSlowIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 :=
  -- m, b
  .note (.rem "\nPayne-Hanek reduction (|x| >= 2^20): mantissa m and biased exponent b of |x|.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  -- P3, P2, P1, P0: context [b, m, ...] then [P3, b, m, ...] and so on
  (.note (.rem "Multiply m by 128 bits of the table of 2^(b-23)/pi, from 32-bit limbs.") <|
  .let_ "P3" (.imul (v# 1) (.table "" W.T3 (v# 0)))
  (.let_ "P2" (.iadd (.imul (v# 2) (.table "" W.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ "P1" (.iadd (.imul (v# 3) (.table "" W.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.imul (v# 4)
      (.table "" W.T0 (v# 3)))
    (.shr (v# 0) 32))
  -- fhi, flo: context [P0, P1, P2, P3, b, m, ax, ux, x]
  (.note (.rem "fhi, flo: the high and low 64 bits of the product.") <|
  .let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  -- r, rem, lb: context [flo, fhi, ...]
  (.note (.rem "\nSplit: the top byte of r is the index i, rounded; rem is the signed rest.") <|
  .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  -- t, i: context [lb, rem, r, flo, fhi, ...]
  (.note (.rem "The rest t of the fraction as a double, in two parts to keep its precision.") <|
  .let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.let_ "i" (.trunc (.shr (v# 3) 56))
  -- y: context [i, t, lb, rem, r, flo, fhi, P0, P1, P2, P3, b, m, ax, ux, x]
  (.let_ "y" (.rnd (crKerIR W))
    (.note (.rem "The reduction used |x|; sine is odd.") <|
    .ite (.lt (v# 16)
        (.f32 0))
      (.neg (v# 0)) (v# 0)))))))))))))))

/-- The exceptions one after another in front of `d`, in the context `[ax, ux, x]`. -/
def crExChainIR : List (BitVec 32 × BitVec 32) → Exp [.u32, .u32, .f32] .f32 →
    Exp [.u32, .u32, .f32] .f32
  | [], d => d
  | (w, y) :: l, d =>
    .ite (.eq (v# 0) (.word w))
      (.ofBits (.xor (.and (v# 1) (.word 0x80000000#32)) (.word y)))
      (crExChainIR l d)

/-- The exceptions in front of `d`, in the context `[ax, ux, x]`: by the hash `H` where it serves
(`ExHash.use`). -/
def crExIR (l : List (BitVec 32 × BitVec 32)) (H : ExHash) (d : Exp [.u32, .u32, .f32] .f32) :
    Exp [.u32, .u32, .f32] .f32 :=
  if H.use l then
    exHashIR H l Var.zero (.ofBits (.xor (.and (v# 2) (.word 0x80000000#32)) (v# 0))) d
  else crExChainIR l d

/-- The whole program. -/
def crIR (W : CRWords) : Exp [.f32] .f32 :=
  .note (.rem "Correctly rounded sine, in round-to-nearest.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.note (.rem "|x| < 2^-12 gives x. Else a few inputs have listed results.") <|
      .ite (.lt (.abs (v# 2)) (.f32 0x39800000)) (.flag .underflow (v# 2) (v# 2))
        (crExIR W.ex .empty (.ite (.lt (.abs (v# 2)) (.f32 0x49800000))
          (crFastIR W) (crSlowIR W))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

theorem crExIR_eval (pool : Nat → Binary32) (l : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (d : Exp [.u32, .u32, .f32] .f32) (ax ux : BitVec 32) (x : Binary32) :
    (crExIR l H d).evalP pool (.cons ax (.cons ux (.cons x .nil))) =
      crExF l ux ax (d.evalP pool (.cons ax (.cons ux (.cons x .nil)))) := by
  unfold crExIR
  split
  · rename_i h
    rw [exHashIR_evalP pool (ExHash.use_ok h), crExF_look]
    simp only [Env.get]
    cases exLook l ax <;> rfl
  · rename_i h
    clear h
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨w, y⟩ := p
      simp only [crExChainIR, crExF, Exp.evalP, Env.get, decide_eq_true_eq, ih]

private theorem crFastIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
    (crFastIR W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      rndF (crKerF W (crRedF x).1
        ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (crRedF x).2)).setWidth 32)) := by
  simp only [crFastIR, Exp.evalP, Env.get, crKerIR_eval]
  rfl

private theorem crSlowIR_eval (W : CRWords) (ax ux : BitVec 32) (x : Binary32) :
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
