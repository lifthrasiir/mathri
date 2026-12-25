/-
The binary32 `asinh`, `acosh` and `atanh` programs that keep their promise in every rounding mode
(`mathri_<f>_p0`), and their models when every binary64 operation rounds in a mode `m`
(`Mathri.IR.Exp.evalM`).

The programs are those of `Mathri.Asinh.F32.Fn` without exceptions, with the last rounding on
the words (`Mathri.F32.rndWF`, the same in every mode), and, for `asinhf` and `atanhf`, a tiny path
returning `x` for `|x| < 2^-12` (the word `0x39800000`): there `arsinh x` and `artanh x` are
within `|x|³/2` of `x`, below half an ulp, so `x` is their correct rounding. (Without it, a
binary64 kernel rounding upward takes `1 + u` to `1 + 2^-52` for a tiny `u`, and the cancellation
in `L(u)` loses all relative accuracy below about `2^-64`.)
-/
module

public import Mathri.Asinh.F32.Fn
public import Mathri.Asinh.F32.AnyMode.Ops
public import Mathri.F32.RndW

@[expose] public section

namespace Mathri.Asinh

set_option maxRecDepth 4000

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Log2 Mathri.NoFma FloatLib.Floats
open Mathri.F32 (nan32 sgnOr wordOf)
open FloatLib.Floats.Formats.BinaryInterchange (FloatFormat Model)
open Mathri.Sinh (sgnInf wHalf)


/-- `l64nRed` in the mode `m`: `(wh, zl)`. -/
def l64nRedM (m : Mode) (z r : Binary64) : Binary64 × Binary64 :=
  let zh := hi z 29
  let zo := sub64M m z zh
  let rh := hi r 31
  let a := sub64M m (mul64M m zh r) (F64.d64 F64.wOne64)
  let b := mul64M m zo r
  let e := sub64M m (mul64M m zo (sub64M m r rh)) (sub64M m b (mul64M m zo rh))
  let wh := add64M m a b
  (wh, add64M m (add64M m (sub64M m a wh) b) e)

/-- `l64nBody` in the mode `m`: `(h, l)`. -/
def l64nBodyM (m : Mode) (W : L64Words) (z r s0 ll : Binary64) : Binary64 × Binary64 :=
  let wh := (l64nRedM m z r).1
  let zl := (l64nRedM m z r).2
  let w1 := hi wh 27
  let th := mul64M m w1 (F64.d64 (wC1a W))
  let t1 := mul64M m (sub64M m wh w1) (F64.d64 (wC1a W))
  let w2 := mul64M m wh wh
  let q := add64M m (mul64M m w2 (add64M m (mul64M m w2 (add64M m (mul64M m wh (F64.d64 W.wC7))
      (F64.d64 W.wC6))) (add64M m (mul64M m wh (F64.d64 W.wC5)) (F64.d64 W.wC4))))
    (add64M m (mul64M m wh (F64.d64 W.wC3)) (F64.d64 W.wC2h))
  let lo := add64M m (add64M m (mul64M m wh (F64.d64 (wC1b W))) (mul64M m zl (F64.d64 W.wC1h)))
    (mul64M m (mul64M m wh (add64M m wh (add64M m zl zl))) q)
  let h := add64M m s0 th
  let e := add64M m (sub64M m s0 h) th
  (h, add64M m (add64M m (add64M m e t1) lo) ll)

/-- `l64KerB` in the mode `m`: the conversion of `k` and the sum `k - a + Lh` round in `m`. -/
def l64KerBM (m : Mode) (body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64)
    (W : L64Words) (x a : Binary64) : Binary64 × Binary64 :=
  body
    (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) -
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) + wAdd) >>> 52 <<< 52)) +
        0x4000000000000000#64).toNat)
    (l64Tab W.R ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))
    (add64M m (sub64M m (cvt64M m ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52))
      a) (l64Tab W.Lh ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45)))
    (l64Tab W.Ll ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))

/-- The kernel of `log2_p0` without FMA in the mode `m`. -/
abbrev l64nKerM (m : Mode) (W : L64Words) : Binary64 → Binary64 → Binary64 × Binary64 :=
  l64KerBM m (l64nBodyM m W) W

/-- `L(u) ≈ log(1 + u)` in the mode `m`. -/
def lpM (m : Mode) (W : L64Words) (u : Binary64) : Binary64 :=
  let vh := add64M m (f64w wOne) u
  let q := ExecFloat.Binary.div (sub64M m u (sub64M m vh (f64w wOne))) vh m
  let small := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits vh)).toNat < wMinN.toNat
  let a : Binary64 := if small then F64.d64 w1076 else F64.d64 w1024
  let x' : Binary64 := if small then mul64M m vh (F64.d64 w2p52) else vh
  let r := l64nKerM m W x' a
  add64M m (mul64M m r.1 (f64w wLn2)) (add64M m (mul64M m r.2 (f64w wLn2)) q)

/-- `asinh a` on `ax` in the mode `m`. -/
def asinhKerM (m : Mode) (W : L64Words) (ax : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  let a2 := mul64M m a a
  lpM m W (add64M m a (ExecFloat.Binary.div a2
    (add64M m (f64w wOne) (ExecFloat.Binary.sqrt (add64M m (f64w wOne) a2) m)) m))

/-- `acosh x` on `ux` in the mode `m`. -/
def acoshKerM (m : Mode) (W : L64Words) (ux : BitVec 32) : Binary64 :=
  let t := sub64M m (extM m (ExecFloat.Binary.ofNatBits ux.toNat)) (f64w wOne)
  lpM m W (add64M m t (ExecFloat.Binary.sqrt (mul64M m t (add64M m t (f64w wTwo))) m))

/-- `atanh a` on `ax` in the mode `m`. -/
def atanhKerM (m : Mode) (W : L64Words) (ax : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  mul64M m (lpM m W (ExecFloat.Binary.div (add64M m a a) (sub64M m (f64w wOne) a) m)) (f64w wHalf)


/-! ## The shells -/

/-- `asinhf` around a kernel on `ax`, rounded on the words, with the tiny path. -/
def asinhfGW (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
    else sgnOr (F32.rndWF (ker (wordOf x &&& 0x7fffffff#32))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then sgnInf x
  else nan32

/-- `atanhf` around a kernel on `ax`, rounded on the words, with the tiny path. -/
def atanhfGW (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
    if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
    else sgnOr (F32.rndWF (ker (wordOf x &&& 0x7fffffff#32))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then sgnInf x
  else nan32

/-- `acoshf` around a kernel on `ux`, rounded on the words. -/
def acoshfGW (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat then
    F32.rndWF (ker (wordOf x))
  else if (wordOf x - 0x3f800000#32).toNat < (0x40000001#32).toNat then
    ExecFloat.Binary.ofNatBits 0x7f800000
  else nan32

/-! ## The programs -/

/-- `asinhf`, in every mode. -/
def asinhfIRW (W : L64Words) : Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "asinhf, faithful in every rounding mode. For finite |x| >= 2^-12: with a = |x|,") <|
  .note (.rem "y = L(u) in binary64, u = a + a^2/(1 + sqrt(1 + a^2)), L(u) ~ log(1 + u); y is") <|
  .note (.rem "rounded to float on its bits (the same in every mode) and gets the sign of x.") <|
  .let_ "ux" (.bits (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word 0x7f800000#32))
    (.note (.rem "\nfinite x: |x| < 2^-12 returns x (arsinh x is within half an ulp of x), else") <|
    .note (.rem "the kernel") <|
    .ite (.ult (.var .zero) (.word 0x39800000#32))
      (.flag .underflow (v# 2) (v# 2))
      (.ofBits (.xor (.bits (F32.rndWIR (asinhKerIR W)))
        (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
    (.note (.rem "\nx = +-inf returns inf with the sign of x, a NaN returns the quiet NaN") <|
    .ite (.ult (.var .zero) (.word 0x7f800001#32))
      (.ofBits (.xor (.word 0x7f800000#32) (.and (.var (.succ .zero)) (.word 0x80000000#32))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- `atanhf`, in every mode. -/
def atanhfIRW (W : L64Words) : Exp [.f32] .f32 :=
  .note (.rem "atanhf, faithful in every rounding mode. For 2^-12 <= |x| < 1: with a = |x|, y =") <|
  .note (.rem "L(2a/(1 - a))/2 in binary64, L(u) ~ log(1 + u); y is rounded to float on its") <|
  .note (.rem "bits and gets the sign of x.") <|
  .let_ "ux" (.bits (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word 0x3f800000#32))
    (.note (.rem "\n|x| < 1: |x| < 2^-12 returns x (artanh x is within half an ulp of x), else") <|
    .note (.rem "the kernel") <|
    .ite (.ult (.var .zero) (.word 0x39800000#32))
      (.flag .underflow (v# 2) (v# 2))
      (.ofBits (.xor (.bits (F32.rndWIR (atanhKerIR W)))
        (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
    (.note (.rem "\n|x| = 1: inf with the sign of x, raising divide-by-zero; |x| > 1 or NaN:") <|
    .note (.rem "quiet NaN, raising invalid unless x is a NaN") <|
    .ite (.ult (.var .zero) (.word 0x3f800001#32))
      (.flag .divByZero (.f32 0)
        (.ofBits (.xor (.word 0x7f800000#32) (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- `acoshf`, in every mode. -/
def acoshfIRW (W : L64Words) : Exp [.f32] .f32 :=
  .note (.rem "acoshf, faithful in every rounding mode. For finite x >= 1: with t = x - 1, y =") <|
  .note (.rem "L(t + sqrt(t(t + 2))) in binary64, L(u) ~ log(1 + u), rounded to float on its") <|
  .note (.rem "bits. The unsigned test ux - bits(1) < 0x40000000 selects exactly 1 <= x < inf.") <|
  .let_ "ux" (.bits (.var .zero))
  (.ite (.ult (.isub (.var .zero) (.word 0x3f800000#32)) (.word 0x40000000#32))
    (F32.rndWIR (acoshKerIR W))
    (.note (.rem "\nx = +inf returns +inf; x < 1 or NaN returns a quiet NaN (invalid unless x") <|
    .note (.rem "is a NaN)") <|
    .ite (.ult (.isub (.var .zero) (.word 0x3f800000#32)) (.word 0x40000001#32))
      (.ofBits (.word 0x7f800000#32))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))

/-! ## The programs compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32)

set_option maxRecDepth 8000 in
private theorem l64nKerIR_evalM (W : L64Words) {Γ : List Ty} (x a : Binary64) (ρ : Env Γ) :
    (l64nKerIR W).evalM m pool (.cons x (.cons a ρ)) =
      ((l64nKerM m W x a).1, (l64nKerM m W x a).2, ()) := by
  simp only [l64nKerIR, hiIR, l64TabIR, Exp.evalM, Env.get]
  rfl

private theorem lpIR_evalM (W : L64Words) {Γ : List Ty} (u : Binary64) (ρ : Env Γ) :
    (lpIR W).evalM m pool (.cons u ρ) = lpM m W u := by
  simp only [lpIR, lpM, Exp.evalM, l64nKerIR_evalM, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]

private theorem asinhKerIR_evalM (W : L64Words) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (asinhKerIR W).evalM m pool (.cons ax ρ) = asinhKerM m W ax := by
  simp only [asinhKerIR, Exp.evalM, Env.get, lpIR_evalM]
  rfl

private theorem acoshKerIR_evalM (W : L64Words) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (acoshKerIR W).evalM m pool (.cons ux ρ) = acoshKerM m W ux := by
  simp only [acoshKerIR, Exp.evalM, Env.get, lpIR_evalM]
  rfl

private theorem atanhKerIR_evalM (W : L64Words) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (atanhKerIR W).evalM m pool (.cons ax ρ) = atanhKerM m W ax := by
  simp only [atanhKerIR, Exp.evalM, Env.get, lpIR_evalM]
  rfl

end

/-- The functions an instance names. -/
def asinhfFnW (W : L64Words) (name : String) : Fn1 := ⟨name, asinhfIRW W⟩
def acoshfFnW (W : L64Words) (name : String) : Fn1 := ⟨name, acoshfIRW W⟩
def atanhfFnW (W : L64Words) (name : String) : Fn1 := ⟨name, atanhfIRW W⟩

/-- **The programs in the mode `m` are the models.** -/
theorem asinhfFnW_runM (m : Mode) (W : L64Words) (name : String) (x : Binary32) :
    (asinhfFnW W name).runM m x = asinhfGW (asinhKerM m W) x := by
  unfold Fn1.runM asinhfFnW asinhfIRW
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, asinhKerIR_evalM, decide_eq_true_eq]
  rfl

theorem atanhfFnW_runM (m : Mode) (W : L64Words) (name : String) (x : Binary32) :
    (atanhfFnW W name).runM m x = atanhfGW (atanhKerM m W) x := by
  unfold Fn1.runM atanhfFnW atanhfIRW
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, atanhKerIR_evalM, decide_eq_true_eq]
  rfl

theorem acoshfFnW_runM (m : Mode) (W : L64Words) (name : String) (x : Binary32) :
    (acoshfFnW W name).runM m x = acoshfGW (acoshKerM m W) x := by
  unfold Fn1.runM acoshfFnW acoshfIRW
  simp only [Exp.evalM, Env.get, F32.rndWIR_evalM, acoshKerIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Asinh
