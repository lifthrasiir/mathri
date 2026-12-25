/-
The binary32 `sinpi`, `cospi` and `tanpi` on one odd polynomial `K(r) ≈ sin(πr)` for
`|r| ≤ 1/2`, all in binary32, as MathriIR programs on the coefficient words `c, cs`:

    ux = bits(x); ax = ux & 0x7fffffff
    ax < word(2^24): on a = |x|, then the sign of x for sinpi and tanpi (`pfSign`):
      a1 = a - ((a + 2^25) - 2^25)          -- a - 4M, |a1| ≤ 2
      w  = a1 (sinpi, tanpi), 1/2 - a1 (cospi)
      t  = w + 1.5·2^23;  r = w - (t - 1.5·2^23)   -- w = n + r, |r| ≤ 1/2
      K(r) = r · P(r·r), P by Horner in binary32: FMAs, or with nf a product and a sum per step
      sinpi, cospi: flip(K(r)) + 0
      tanpi:        (flip(K(r)) + 0) / flip(K(1/2 - |r|))
    where flip(y) = y with its sign changed when n is odd (the low bit of t's word).
    otherwise, x finite:  as `Mathri.Pi.F32.Fn` (`pfBig`)
    otherwise:            NaN

Both tests are integer compares of the word `ax`, the main path's first: in SPMD that is about
10% faster than a float test `|x| < 2^24` nested inside the finiteness test.

There is no branch on `a`: every `a < 2^24` takes the same straight line (`Mathri.Pi.Mod1.Red`).
The `+ 0` turns a zero into `+0`.
-/
module

public import Mathri.Pi.F32.Mod1.Red
public import Mathri.Pi.F32.Fn
public import Mathri.Sin.F32.OddPolyIR
public import Mathri.Pi.F32.NoFma.Poly

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.IR Mathri.Kernel Mathri.Pi FloatLib.Floats

/-! ## The Lean model -/

/-- `y`, negated when the low bit of `t`'s word is set. -/
def flip (y t : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) ^^^
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits t) <<< 31)).toNat)

/-- Horner's rule: with FMA (`hornerF`), or without (`nf`, `hornerMA`). -/
def kH : Bool → Binary32 → Binary32 → List Binary32 → Binary32
  | false => hornerF
  | true => hornerMA

/-- The kernel `K(r) = r · P(r·r)`. -/
def kK (nf : Bool) (c : Binary32) (cs : List Binary32) (r : Binary32) : Binary32 :=
  r * kH nf (r * r) c cs

/-- The rest of the program after `a1`. -/
def mMain (nf : Bool) (c : Binary32) (cs : List Binary32) (fn : PiFn) (a1 : Binary32) : Binary32 :=
  match fn with
  | .tan => (flip (kK nf c cs (mR (mW .tan a1))) (mT (mW .tan a1)) + ExecFloat.Binary.ofNatBits 0) /
      flip (kK nf c cs (chalf - ExecFloat.Binary.abs (mR (mW .tan a1)))) (mT (mW .tan a1))
  | fn => flip (kK nf c cs (mR (mW fn a1))) (mT (mW fn a1)) + ExecFloat.Binary.ofNatBits 0

/-- The positive path on `a = |x| < 2^24`. -/
def mPos (nf : Bool) (c : Binary32) (cs : List Binary32) (fn : PiFn) (a : Binary32) : Binary32 :=
  mMain nf c cs fn (mA a)

/-- The whole function. -/
def mF (nf : Bool) (c : Binary32) (cs : List Binary32) (fn : PiFn) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x4b800000#32).toNat then
    pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (mPos nf c cs fn (ExecFloat.Binary.abs x))
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    pfBig fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- `flip(y, t)`. -/
def flipIR {Γ : List Ty} (y t : Exp Γ .f32) : Exp Γ .f32 :=
  .ofBits (.xor (.bits y) (.shl (.bits t) 31))

/-- The kernel on `r` (variable 0). -/
def kIR {Γ : List Ty} (nf : Bool) (c : Nat) (cs : List Nat) : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "K(r) = r*P(r^2), close to sin(pi*r) for |r| <= 1/2.") <|
  .let_ "r2" (.mul (v# 0) (v# 0)) (.mul (v# 1) (if nf then hornerMAIR c cs else hornerIR c cs))

theorem kIR_eval {Γ : List Ty} (nf : Bool) (c : Nat) (cs : List Nat) (r : Binary32) (ρ : Env Γ) :
    (kIR nf c cs).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons r ρ) =
      kK nf (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits) r := by
  cases nf <;> simp only [kIR, Exp.evalP, Env.get, hornerIR_eval, hornerMAIR_eval, kK, kH,
    Bool.false_eq_true, ite_false, ite_true]

/-- The rest after `a1` (variable 0), in the variables `w, t, r`. -/
def mainIR {Γ : List Ty} (nf : Bool) (c : Nat) (cs : List Nat) (fn : PiFn) : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "w = n + r with n an integer and |r| <= 1/2; the parity of n is the low bit of t.") <|
  .note (.rem "cospi uses w = 1/2 - a1.") <|
  .let_ "w" (match fn with | .cos => .sub (.f32 0x3f000000) (v# 0) | _ => v# 0)
  (.let_ "t" (.add (v# 0) (.f32 0x4b400000))
  (.let_ "r" (.sub (v# 1) (.sub (v# 0) (.f32 0x4b400000)))
    (match fn with
    | .tan => .note (.rem "tanpi = sin/cos, with sine K(r) and cosine K(1/2 - |r|), both with") <|
      .note (.rem "the sign flipped for odd n. Adding +0 makes a zero sine +0.") <|
        .let_ "k" (kIR nf c cs)
          (.let_ "kc" (.let_ "rc" (.sub (.f32 0x3f000000) (.abs (v# 1))) (kIR nf c cs))
          (.div (.add (flipIR (v# 1) (v# 3)) (.f32 0)) (flipIR (v# 0) (v# 3))))
    | _ => .note (.rem "The result is K(r), sign flipped for odd n. Adding +0 makes a zero +0.") <|
        .let_ "k" (kIR nf c cs) (.add (flipIR (v# 0) (v# 2)) (.f32 0)))))

theorem mainIR_eval {Γ : List Ty} (nf : Bool) (c : Nat) (cs : List Nat) (fn : PiFn) (a1 : Binary32)
    (ρ : Env Γ) :
    (mainIR nf c cs fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a1 ρ) =
      mMain nf (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits) fn a1 := by
  cases fn <;>
  · simp only [mainIR, flipIR, Exp.evalP, Env.get, kIR_eval]
    rfl

/-- The positive path, in the context `[ax, ux, x]`. -/
def posIR (nf : Bool) (c : Nat) (cs : List Nat) (fn : PiFn) : Exp [.u32, .u32, .f32] .f32 :=
  .note (.rem "a1 = a - 4M with |a1| <= 2: taking off a multiple of 4 changes nothing.") <|
  .let_ "a" (.abs (v# 2))
    (.let_ "a1" (.sub (v# 0) (.sub (.add (v# 0) (.f32 0x4c000000)) (.f32 0x4c000000)))
      (mainIR nf c cs fn))

theorem posIR_eval (nf : Bool) (c : Nat) (cs : List Nat) (fn : PiFn) (ax ux : BitVec 32) (x : Binary32) :
    (posIR nf c cs fn).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      mPos nf (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits) fn
        (ExecFloat.Binary.abs x) := by
  simp only [posIR, Exp.evalP, Env.get, mainIR_eval]
  rfl

/-- The whole program. -/
def progIR (nf : Bool) (c : Nat) (cs : List Nat) (fn : PiFn) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x4b800000#32))
      (pfSignIR fn (posIR nf c cs fn))
      (.ite (.ult (v# 0) (.word 0x7f800000#32))
        (pfBigIR fn)
        (.note (.rem "\nx is infinity or NaN: the result is NaN.") <|
          .flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- The function an instance names. -/
def mFn (nf : Bool) (c : Nat) (cs : List Nat) (fn : PiFn) (name : String) : Fn1 :=
  ⟨name, progIR nf c cs fn⟩

theorem mFn_run (nf : Bool) (c : Nat) (cs : List Nat) (fn : PiFn) (name : String) (x : Binary32) :
    (mFn nf c cs fn name).run x =
      mF nf (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits) fn x := by
  cases fn <;>
  · unfold mFn Fn1.run Exp.eval progIR
    simp only [pfSignIR, pfBigIR, Exp.evalP, Env.get, decide_eq_true_eq, posIR_eval]
    unfold mF pfSign pfBig
    rfl

end Mathri.Pi.Mod1
