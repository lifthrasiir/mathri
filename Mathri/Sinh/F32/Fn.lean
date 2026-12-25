/-
The binary32 `sinh`, `cosh` and `tanh` as MathriIR programs, and their Lean models. All three work
on `a = |x|` in binary64 and round once; `E⁺ ≈ e^a` and `E⁻ ≈ e^-a` are the binary32 `exp`'s
kernel (`Mathri.Exp.efKerF`) on the binary32 values `a` and `-a`:

    ux = bits(x), ax = ux & 0x7fffffff, a = |x|

    sinhf:  ax ≥ 0x42b2d4fd  → ±∞ for finite x and ±∞ (|sinh x| ≥ 2^128), NaN for NaN
            a < 1/8          → a + a³·(S3 + a²·(S5 + a²·(S7 + a²·S9)))
            otherwise        → (E⁺ - E⁻)·0.5
    coshf:  ax ≥ 0x42b2d4fd  → +∞ for finite x and ±∞ (cosh x ≥ 2^128), NaN for NaN
            otherwise        → (E⁺ + E⁻)·0.5
    tanhf:  ax ≥ 0x41200000  → ±1 for finite x and ±∞ (|x| ≥ 10: RN(tanh x) = ±1), NaN for NaN
            otherwise        → sinh's kernel / cosh's kernel

`sinhf` and `tanhf` are odd: they flip the sign of the result for a negative `x`. `S3 … S9` are the
binary64 values nearest to `1/3!, 1/5!, 1/7!, 1/9!`. The exceptions (`(ax, |result|)`) go in front
of the rounded kernel. No FMA.
-/
module

public import Mathri.Exp.F32.Fn
public import Mathri.Atan.F32.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.F32 (nan32 ofW sgnOr wordOf)
open Mathri.Atan (atExF atExIR atExIR_eval)

/-- The words of an instance: the `exp` kernel's, and the coefficients of the odd polynomial. -/
structure ShWords where
  E : EfWords
  wS3 : Nat
  wS5 : Nat
  wS7 : Nat
  wS9 : Nat

/-- `0.5`. -/
def wHalf : Nat := 0x3fe0000000000000

/-- The binary32 of word `w`. -/
abbrev w32 (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-! ## The Lean model -/

/-- `E⁺ ≈ e^a`, on `ax`. -/
def shEP (S : ShWords) (ax : BitVec 32) : Binary64 := efKerF S.E (w32 ax)

/-- `E⁻ ≈ e^-a`, on `ax`. -/
def shEN (S : ShWords) (ax : BitVec 32) : Binary64 := efKerF S.E (w32 (ax ||| 0x80000000#32))

/-- The odd polynomial `≈ sinh a` for `a < 1/8`. -/
def shPolyF (S : ShWords) (a : Binary64) : Binary64 :=
  let a2 := a * a
  a + a * a2 * (f64w S.wS3 + a2 * (f64w S.wS5 + a2 * (f64w S.wS7 + a2 * f64w S.wS9)))

/-- `sinh a`, on `ax`. -/
def sinhKerF (S : ShWords) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x3e000000#32).toNat then shPolyF S (ofW ax)
  else (shEP S ax - shEN S ax) * f64w wHalf

/-- `cosh a`, on `ax`. -/
def coshKerF (S : ShWords) (ax : BitVec 32) : Binary64 :=
  (shEP S ax + shEN S ax) * f64w wHalf

/-- `tanh a`, on `ax`. -/
def tanhKerF (S : ShWords) (ax : BitVec 32) : Binary64 :=
  sinhKerF S ax / coshKerF S ax

/-- The word of `±∞` with the sign of `x`. -/
def sgnInf (x : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits ((0x7f800000#32 ^^^ (wordOf x &&& 0x80000000#32)).toNat)

/-- The word of `±1` with the sign of `x`. -/
def sgnOne (x : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits ((0x3f800000#32 ^^^ (wordOf x &&& 0x80000000#32)).toNat)

/-- The whole `sinhf` around a kernel on `ax`. -/
def sinhfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat then
    sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32) (rndF (ker (wordOf x &&& 0x7fffffff#32))))
      (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then sgnInf x
  else nan32

/-- The whole `coshf` around a kernel on `ax`. -/
def coshfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat then
    atExF ex (wordOf x &&& 0x7fffffff#32) (rndF (ker (wordOf x &&& 0x7fffffff#32)))
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits 0x7f800000
  else nan32

/-- The whole `tanhf` around a kernel on `ax`. -/
def tanhfG (ker : BitVec 32 → Binary64) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) :
    Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat then
    sgnOr (atExF ex (wordOf x &&& 0x7fffffff#32) (rndF (ker (wordOf x &&& 0x7fffffff#32))))
      (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then sgnOne x
  else nan32

abbrev sinhfF (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  sinhfG (sinhKerF S) ex

abbrev coshfF (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  coshfG (coshKerF S) ex

abbrev tanhfF (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) : Binary32 → Binary32 :=
  tanhfG (tanhKerF S) ex

/-! ## The programs -/

/-- `e^x` by the `exp` kernel, in a context `[x, …]` (`Mathri.Exp.efKerIR` on any context). -/
def shExpIR (E : EfWords) {Γ : List Ty} : Exp (.f32 :: Γ) .f64 :=
  -- [xd, x, …]
  .note (.rem "e^x by the kernel of expf: t ~ x/log 2; adding the shifter rounds t to the table's \
      grid as s.") <|
    .let_ "xd" (.ext (.var .zero))
  -- [t, xd, x, …]
  (.let_ "t" (.mul64 (.var .zero) (.f64 E.wIH))
  -- [s, t, xd, x, …]
  (.let_ "s" (.add64 (.var .zero) (.f64 wSH))
  -- [r, s, t, xd, x, …]
  (.note (.rem "r is the rest, with the low part of 1/log 2; sb, the bits of s, holds the table \
      index and the exponent.") <|
    .let_ "r" (.add64 (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.f64 wSH)))
      (.mul64 (.var (.succ (.succ .zero))) (.f64 E.wIL)))
  -- [sb, r, s, t, xd, x, …]
  (.let_ "sb" (.bits64 (.var (.succ .zero))) (e2CoreIR E.W)))))

/-- The odd polynomial, in a context `[a, …]`. -/
def shPolyIR (S : ShWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [a2, a, …]
  .note (.rem "sinh a ~ a + a^3*(S3 + a^2*(S5 + a^2*(S7 + a^2*S9))), for small a.") <|
    .let_ "a2" (.mul64 (.var .zero) (.var .zero))
  (.add64 (.var (.succ .zero))
    (.mul64 (.mul64 (.var (.succ .zero)) (.var .zero))
      (.add64 (.f64 S.wS3) (.mul64 (.var .zero) (.add64 (.f64 S.wS5) (.mul64 (.var .zero)
        (.add64 (.f64 S.wS7) (.mul64 (.var .zero) (.f64 S.wS9)))))))))

/-- `E⁺` and `E⁻`, then `body`, in a context `[ax, …]`. -/
def shExpsIR (S : ShWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .u32 :: Γ) t) : Exp (.u32 :: Γ) t :=
  -- [ep, ax, …]
  .note (.rem "ep ~ e^a and en ~ e^-a.") <|
    .let_ "ep" (.let_ "a" (.ofBits (.var .zero)) (shExpIR S.E))
  -- [en, ep, ax, …]
  (.let_ "en" (.let_ "na" (.ofBits (.or (.var (.succ .zero)) (.word 0x80000000#32))) (shExpIR S.E)) body)

/-- `sinh a` from `ax`, in a context `[en, ep, ax, …]`. -/
def shSinIR (S : ShWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "\nsinh a: the polynomial below 1/8, where the difference would cancel, else (e^a - \
      e^-a)/2.") <|
  .ite (.ult (.var (.succ (.succ .zero))) (.word 0x3e000000#32))
    (.let_ "a" (.ext (.ofBits (.var (.succ (.succ .zero))))) (shPolyIR S))
    (.mul64 (.sub64 (.var (.succ .zero)) (.var .zero)) (.f64 wHalf))

/-- `cosh a`, in a context `[en, ep, …]`. -/
def shCosIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "\ncosh a = (e^a + e^-a)/2.") <|
  .mul64 (.add64 (.var (.succ .zero)) (.var .zero)) (.f64 wHalf)

/-- `sinh a`, in a context `[ax, …]`: the exponentials only off the polynomial. -/
def sinhKerIR (S : ShWords) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "sinh a: the polynomial below 1/8, else (e^a - e^-a)/2.") <|
  .ite (.ult (.var .zero) (.word 0x3e000000#32))
    (.let_ "a" (.ext (.ofBits (.var .zero))) (shPolyIR S))
    (shExpsIR S (.mul64 (.sub64 (.var (.succ .zero)) (.var .zero)) (.f64 wHalf)))

/-- `cosh a`, in a context `[ax, …]`. -/
def coshKerIR (S : ShWords) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  shExpsIR S shCosIR

/-- `tanh a`, in a context `[ax, …]`. -/
def tanhKerIR (S : ShWords) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  shExpsIR S (.div64 (shSinIR S) shCosIR)

/-- An odd shell: below the word `lim`, the rounded kernel on `ax` with the exceptions and the sign
of `x`; up to `∞`, the word `big` with that sign; NaN otherwise. The flags (`Flag`): underflow on a
subnormal `x`, whose result is `x` rounded; `big` through `fl` (`ovfIR` where it overflows). -/
def oddIR (lim big : BitVec 32) (ker : Exp [.u32, .u32, .f32] .f64)
    (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (fl : Exp [.u32, .u32, .f32] .f32 → Exp [.u32, .u32, .f32] .f32 := id) : Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "Odd function: compute on |x| (ax is its bits), then give the result the sign of \
      x.") <|
    .let_ "ux" (.bits (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word lim))
    (.flag .underflow (v# 2) (.ofBits (.xor (.bits (atExIR ex H (.rnd ker)))
      (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
    (.note (.rem "\nAt and above the limit: a constant with the sign of x; NaN for NaN.") <|
      .ite (.ult (.var .zero) (.word 0x7f800001#32))
      (fl (.ofBits (.xor (.word big) (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- `e`, raising overflow unless `x` (in the context `[ax, ux, x]`) is infinite: `x · 2^100` is
finite and its square overflows for a finite `|x| ≥ 2^-14` (the shells call it from `|x| > 89`), and
`∞ · ∞` raises nothing. -/
def ovfIR (e : Exp [.u32, .u32, .f32] .f32) : Exp [.u32, .u32, .f32] .f32 :=
  .flag .overflow (.mul (v# 2) (.f32 0x71800000)) e

/-- `sinhf`. -/
def sinhfIR (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  oddIR 0x42b2d4fd#32 0x7f800000#32 (sinhKerIR S) ex H ovfIR

/-- `tanhf`. -/
def tanhfIR (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  oddIR 0x41200000#32 0x3f800000#32 (tanhKerIR S) ex H

/-- `coshf`. -/
def coshfIR (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .note (.rem "cosh is even: it depends only on |x| (ax is its bits).") <|
    .let_ "ux" (.bits (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word 0x42b2d4fd#32))
    (atExIR ex H (.rnd (coshKerIR S)))
    (.note (.rem "\n|x| at least 0x42b2d4fd (about 89.4): overflow to +inf; NaN for NaN.") <|
      .ite (.ult (.var .zero) (.word 0x7f800001#32))
      (ovfIR (.ofBits (.word 0x7f800000#32)))
      (.ofBits (.word 0x7fc00000#32)))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

private theorem shExpIR_eval (E : EfWords) {Γ : List Ty} (x : Binary32) (ρ : Env Γ) :
    (shExpIR E).evalP pool (.cons x ρ) = efKerF E x := by
  simp only [shExpIR, Exp.evalP, Env.get, e2CoreIR_eval]
  rfl

private theorem shPolyIR_eval (S : ShWords) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (shPolyIR S).evalP pool (.cons a ρ) = shPolyF S a := by
  simp only [shPolyIR, Exp.evalP, Env.get]
  rfl

private theorem shExpsIR_eval (S : ShWords) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .u32 :: Γ) t) (ax : BitVec 32) (ρ : Env Γ) :
    (shExpsIR S body).evalP pool (.cons ax ρ) =
      body.evalP pool (.cons (shEN S ax) (.cons (shEP S ax) (.cons ax ρ))) := by
  simp only [shExpsIR, Exp.evalP, Env.get, shExpIR_eval]
  rfl

theorem sinhKerIR_eval (S : ShWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (sinhKerIR S).evalP pool (.cons ax ρ) = sinhKerF S ax := by
  simp only [sinhKerIR, Exp.evalP, Env.get, shPolyIR_eval, shExpsIR_eval, decide_eq_true_eq]
  rfl

theorem coshKerIR_eval (S : ShWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (coshKerIR S).evalP pool (.cons ax ρ) = coshKerF S ax := by
  simp only [coshKerIR, shCosIR, Exp.evalP, Env.get, shExpsIR_eval]
  rfl

theorem tanhKerIR_eval (S : ShWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (tanhKerIR S).evalP pool (.cons ax ρ) = tanhKerF S ax := by
  simp only [tanhKerIR, shSinIR, shCosIR, Exp.evalP, Env.get, shPolyIR_eval, shExpsIR_eval,
    decide_eq_true_eq]
  rfl

end

private theorem sinhfIR_eval (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (sinhfIR S ex H).eval (.cons x .nil) = sinhfF S ex x := by
  unfold Exp.eval sinhfIR oddIR
  simp only [Exp.evalP, Env.get, atExIR_eval, sinhKerIR_eval, decide_eq_true_eq]
  rfl

private theorem tanhfIR_eval (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (tanhfIR S ex H).eval (.cons x .nil) = tanhfF S ex x := by
  unfold Exp.eval tanhfIR oddIR
  simp only [Exp.evalP, Env.get, atExIR_eval, tanhKerIR_eval, decide_eq_true_eq]
  rfl

private theorem coshfIR_eval (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash)
    (x : Binary32) : (coshfIR S ex H).eval (.cons x .nil) = coshfF S ex x := by
  unfold Exp.eval coshfIR
  simp only [Exp.evalP, Env.get, atExIR_eval, coshKerIR_eval, decide_eq_true_eq]
  rfl

/-- The functions an instance names. -/
def sinhfFn (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, sinhfIR S ex H⟩

def coshfFn (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, coshfIR S ex H⟩

def tanhfFn (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, tanhfIR S ex H⟩

theorem sinhfFn_run (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (sinhfFn S ex name H).run x = sinhfF S ex x :=
  sinhfIR_eval S ex H x

theorem coshfFn_run (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (coshfFn S ex name H).run x = coshfF S ex x :=
  coshfIR_eval S ex H x

theorem tanhfFn_run (S : ShWords) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (tanhfFn S ex name H).run x = tanhfF S ex x :=
  tanhfIR_eval S ex H x

end Mathri.Sinh
