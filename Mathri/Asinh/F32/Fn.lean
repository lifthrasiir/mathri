/-
The binary32 `asinh`, `acosh` and `atanh` as MathriIR programs, and their Lean models. All three
compute `log(1 + u)` in binary64 for some `u ≥ 0` and round once. The kernel `L(u)`:

    vh = 1 + u,  vl = u - (vh - 1),  q = vl/vh          (vh + vl = 1 + u for vh < 2^53)
    (h, l) = log2 vh                                    (the FMA-free kernel of binary64 log2_p0)
    L(u) = h·LN2 + (l·LN2 + q)                          (LN2 = RN(log 2))

and on `a = |x|` (`x` itself for `acosh`), in binary64:

    asinhf:  u = a + a²/(1 + √(1 + a²))      asinh a = log(1 + u)
    acoshf:  t = x - 1, u = t + √(t·(t + 2))  acosh x = log(1 + u)
    atanhf:  u = 2a/(1 - a)                   atanh a = log(1 + u)/2

The shells: `asinhf` returns `±∞` on `±∞`; `acoshf` takes the finite `x ≥ 1` (words
`0x3f800000 … 0x7f7fffff`), returns `+∞` on `+∞` and NaN elsewhere; `atanhf` takes `|x| < 1`,
returns `±∞` on `±1` and NaN for `|x| > 1`. `asinhf` and `atanhf` are odd. No FMA.
-/
module

public import Mathri.Sinh.F32.Fn
public import Mathri.Log2.F64.P0.NoFma.Fn

@[expose] public section

namespace Mathri.Asinh

set_option maxRecDepth 4000

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Log2 FloatLib.Floats
open Mathri.F32 (nan32 ofW sgnOr wordOf)
open Mathri.Atan (atExF atExIR atExIR_eval)
open Mathri.Sinh (sgnInf oddIR wHalf)

/-- `1`. -/
def wOne : Nat := 0x3ff0000000000000

/-- `2`. -/
def wTwo : Nat := 0x4000000000000000

/-- `RN(log 2)`. -/
def wLn2 : Nat := 0x3fe62e42fefa39ef

/-! ## The Lean model -/

/-- `L(u) ≈ log(1 + u)`. -/
def lpF (W : L64Words) (u : Binary64) : Binary64 :=
  let vh := f64w wOne + u
  let q := (u - (vh - f64w wOne)) / vh
  let p := l64Pre vh
  let r := l64nKer W p.1 p.2.1
  r.1 * f64w wLn2 + (r.2 * f64w wLn2 + q)

/-- `asinh a`, on `ax`. -/
def asinhKerF (W : L64Words) (ax : BitVec 32) : Binary64 :=
  let a := ofW ax
  let a2 := a * a
  lpF W (a + a2 / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a2)))

/-- `acosh x`, on `ux`. -/
def acoshKerF (W : L64Words) (ux : BitVec 32) : Binary64 :=
  let t := ofW ux - f64w wOne
  lpF W (t + ExecFloat.Binary.sqrt (t * (t + f64w wTwo)))

/-- `atanh a`, on `ax`. -/
def atanhKerF (W : L64Words) (ax : BitVec 32) : Binary64 :=
  let a := ofW ax
  lpF W ((a + a) / (f64w wOne - a)) * f64w wHalf

/-- The whole `asinhf` around a kernel on `ax`. -/
def asinhfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32) (rndF (ker (wordOf x &&& 0x7fffffff#32))))
      (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then sgnInf x
  else nan32

/-- The whole `atanhf` around a kernel on `ax`. -/
def atanhfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
    sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32) (rndF (ker (wordOf x &&& 0x7fffffff#32))))
      (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then sgnInf x
  else nan32

/-- The whole `acoshf` around a kernel on `ux`: `ux - 0x3f800000` below `0x40000000` is a finite
`x ≥ 1`, and equal to it is `+∞`. -/
def acoshfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat then
    atExF ex (wordOf x) (rndF (ker (wordOf x)))
  else if (wordOf x - 0x3f800000#32).toNat < (0x40000001#32).toNat then
    ExecFloat.Binary.ofNatBits 0x7f800000
  else nan32

abbrev asinhfF (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  asinhfG (asinhKerF W) ex

abbrev acoshfF (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  acoshfG (acoshKerF W) ex

abbrev atanhfF (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  atanhfG (atanhKerF W) ex

/-! ## The programs -/

/-- `L(u)`, in a context `[u, …]`. -/
def lpIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [vh, u, …]
  .note (.rem "\nL(u) ~ log(1 + u): 1 + u = vh + vl, q = vl/vh corrects what vh loses, and") <|
  .note (.rem "log(1 + u) ~ h*LN2 + (l*LN2 + q), h + l ~ log2 vh, LN2 ~ log 2") <|
  .let_ "vh" (.add64 (.f64 wOne) (.var .zero))
  -- [q, vh, u, …]
  (.let_ "q" (.div64 (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.f64 wOne))) (.var .zero))
  -- [ux, q, vh, u, …]
  (.let_ "vb" (.bits64 (.var (.succ .zero)))
  -- [a, ux, q, vh, u, …]
  (.note (.rem "the scaling of a subnormal input by 2^52 with bias a = 1076 (vh >= 1 is never") <|
  .note (.rem "subnormal)") <|
  .let_ "a" (.ite (.ult (.var .zero) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- [x', a, ux, q, vh, u, …]
  (.let_ "xp" (.ite (.ult (.var (.succ .zero)) (.word wMinN))
      (.mul64 (.var (.succ (.succ (.succ .zero)))) (.f64 w2p52))
      (.var (.succ (.succ (.succ .zero)))))
  -- [l, h, x', a, ux, q, vh, u, …]
  (.unpack (names := ["h", "l"]) (l64nKerIR W)
    (.add64 (.mul64 (.var (.succ .zero)) (.f64 wLn2))
      (.add64 (.mul64 (.var .zero) (.f64 wLn2))
        (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

/-- `asinh a`, in a context `[ax, …]`. -/
def asinhKerIR (W : L64Words) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [a, ax, …]
  .note (.rem "arsinh a = log(1 + u), u = a + a^2/(1 + sqrt(1 + a^2))") <|
  .let_ "a" (.ext (.ofBits (.var .zero)))
  -- [a2, a, ax, …]
  (.let_ "a2" (.mul64 (.var .zero) (.var .zero))
  (.let_ "u" (.add64 (.var (.succ .zero)) (.div64 (.var .zero)
      (.add64 (.f64 wOne) (.sqrt64 (.add64 (.f64 wOne) (.var .zero))))))
    (lpIR W)))

/-- `acosh x`, in a context `[ux, …]`. -/
def acoshKerIR (W : L64Words) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [t, ux, …]
  .note (.rem "arcosh x = log(1 + u), u = t + sqrt(t(t + 2)), t = x - 1") <|
  .let_ "t" (.sub64 (.ext (.ofBits (.var .zero))) (.f64 wOne))
  (.let_ "u" (.add64 (.var .zero) (.sqrt64 (.mul64 (.var .zero) (.add64 (.var .zero) (.f64 wTwo)))))
    (lpIR W))

/-- `atanh a`, in a context `[ax, …]`. -/
def atanhKerIR (W : L64Words) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [a, ax, …]
  .note (.rem "artanh a = log(1 + u)/2, u = 2a/(1 - a)") <|
  .let_ "a" (.ext (.ofBits (.var .zero)))
  (.mul64 (.let_ "u" (.div64 (.add64 (.var .zero) (.var .zero)) (.sub64 (.f64 wOne) (.var .zero)))
    (lpIR W)) (.f64 wHalf))

/-- `asinhf`. -/
def asinhfIR (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .note (.rem "asinhf, rounding to nearest: the binary64 logarithm on a = |x|, one rounding to") <|
  .note (.rem "float, the listed exceptions, then the sign of x") <|
  oddIR 0x7f800000#32 0x7f800000#32 (asinhKerIR W) ex H

/-- `atanhf`. -/
def atanhfIR (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "atanhf, rounding to nearest: the binary64 logarithm on a = |x|, one rounding to") <|
  .note (.rem "float, listed exceptions, then the sign of x") <|
  .let_ "ux" (.bits (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word 0x3f800000#32))
    (.flag .underflow (v# 2) (.ofBits (.xor (.bits (atExIR ex H (.rnd (atanhKerIR W))))
      (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
    (.note (.rem "\n|x| = 1: inf with the sign of x, raising divide-by-zero; |x| > 1 or NaN:") <|
    .note (.rem "quiet NaN") <|
    .ite (.ult (.var .zero) (.word 0x3f800001#32))
      (.flag .divByZero (.f32 0)
        (.ofBits (.xor (.word 0x7f800000#32) (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- `acoshf`. -/
def acoshfIR (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  -- [ux, x]
  .note (.rem "acoshf, rounding to nearest: for finite x >= 1 the binary64 logarithm, one") <|
  .note (.rem "rounding to float and the listed exceptions. ux - bits(1) < 0x40000000") <|
  .note (.rem "(unsigned) selects 1 <= x < inf.") <|
  .let_ "ux" (.bits (.var .zero))
  (.ite (.ult (.isub (.var .zero) (.word 0x3f800000#32)) (.word 0x40000000#32))
    (atExIR ex H (.rnd (acoshKerIR W)))
    (.note (.rem "\n+inf returns +inf; x < 1 or NaN returns a quiet NaN") <|
    .ite (.ult (.isub (.var .zero) (.word 0x3f800000#32)) (.word 0x40000001#32))
      (.ofBits (.word 0x7f800000#32))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

private theorem lpIR_eval (W : L64Words) {Γ : List Ty} (u : Binary64) (ρ : Env Γ) :
    (lpIR W).evalP pool (.cons u ρ) = lpF W u := by
  simp only [lpIR, lpF, l64Pre, Exp.evalP, l64nKerIR_eval, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (f64w wOne + u))).toNat < wMinN.toNat <;>
    simp only [hs, ↓reduceIte, f64w, F64.d64]

theorem asinhKerIR_eval (W : L64Words) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (asinhKerIR W).evalP pool (.cons ax ρ) = asinhKerF W ax := by
  simp only [asinhKerIR, Exp.evalP, Env.get, lpIR_eval]
  rfl

theorem acoshKerIR_eval (W : L64Words) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (acoshKerIR W).evalP pool (.cons ux ρ) = acoshKerF W ux := by
  simp only [acoshKerIR, Exp.evalP, Env.get, lpIR_eval]
  rfl

theorem atanhKerIR_eval (W : L64Words) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (atanhKerIR W).evalP pool (.cons ax ρ) = atanhKerF W ax := by
  simp only [atanhKerIR, Exp.evalP, Env.get, lpIR_eval]
  rfl

end

private theorem asinhfIR_eval (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (asinhfIR W ex H).eval (.cons x .nil) = asinhfF W ex x := by
  unfold Exp.eval asinhfIR oddIR
  simp only [Exp.evalP, Env.get, atExIR_eval, asinhKerIR_eval, decide_eq_true_eq]
  rfl

private theorem atanhfIR_eval (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (atanhfIR W ex H).eval (.cons x .nil) = atanhfF W ex x := by
  unfold Exp.eval atanhfIR
  simp only [Exp.evalP, Env.get, atExIR_eval, atanhKerIR_eval, decide_eq_true_eq]
  rfl

private theorem acoshfIR_eval (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (acoshfIR W ex H).eval (.cons x .nil) = acoshfF W ex x := by
  unfold Exp.eval acoshfIR
  simp only [Exp.evalP, Env.get, atExIR_eval, acoshKerIR_eval, decide_eq_true_eq]
  rfl

/-- The functions an instance names. -/
def asinhfFn (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, asinhfIR W ex H⟩

def acoshfFn (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, acoshfIR W ex H⟩

def atanhfFn (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, atanhfIR W ex H⟩

theorem asinhfFn_run (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (asinhfFn W ex name H).run x = asinhfF W ex x :=
  asinhfIR_eval W ex H x

theorem acoshfFn_run (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (acoshfFn W ex name H).run x = acoshfF W ex x :=
  acoshfIR_eval W ex H x

theorem atanhfFn_run (W : L64Words) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (atanhfFn W ex name H).run x = atanhfF W ex x :=
  atanhfIR_eval W ex H x

end Mathri.Asinh
