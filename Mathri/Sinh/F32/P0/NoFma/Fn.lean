/-
The FMA-free binary32 `sinh`, `cosh` and `tanh` on one binary64 kernel with no table, and their
Lean models. With `a = |x|` in binary64:

    t  = a·INV + SH,  n = t - SH,  r = a - n·LN2          -- n = round(a/log 2), |r| ≤ 0.3467
    hi = 2^(n-1), lo = 2^(-n-1)                          -- from the word of t
    A  = hi - lo,  B = hi + lo                           -- ≈ sinh(n·log 2), cosh(n·log 2)
    s  = r·r,  s2 = s·s
    C  = (1 + s·C2) + s2·(C4 + s·C6)                     -- ≈ cosh r
    S  = r + (r·s)·((S3 + s·S5) + s2·S7)                 -- ≈ sinh r

    sinhf: A·C + B·S,  coshf: B·C + A·S,  tanhf: (A·C + B·S)/(B·C + A·S)

`INV ≈ 1/log 2`, `LN2 ≈ log 2`, `SH = 1.5·2^52`. `C2 … C6` and `S3 … S7` are binary64 coefficients
fitted to `cosh` and `sinh` on `[-0.3467, 0.3467]`. The shells are those of `Mathri.Sinh.F32.Fn`
with no exceptions: `±∞` from the threshold `0x42b2d4fd` up (`sinh`, `cosh`), `±1` from `10` up
(`tanh`). No FMA.
-/
module

public import Mathri.Sinh.F32.Fn
public import Mathri.Exp.F64.Fn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp FloatLib.Floats
open Mathri.F32 (ofW)
open Mathri.Atan (atExIR_eval)

/-! ## The words -/

/-- `RN(1/log 2)`. -/
def nfInv : Nat := 0x3ff71547652b82fe
/-- `RN(log 2)`. -/
def nfLn2 : Nat := 0x3fe62e42fefa39ef
/-- The coefficients of `cosh`. -/
def nfC2 : Nat := 0x3fe0000000b95df5
def nfC4 : Nat := 0x3fa5554e8e8cf598
def nfC6 : Nat := 0x3f56d434d32cc595
/-- The coefficients of `sinh`. -/
def nfS3 : Nat := 0x3fc5555555a7b04d
def nfS5 : Nat := 0x3f81110e0e528fc9
def nfS7 : Nat := 0x3f2a12515da60dae
/-- The word of `1/2`, whose exponent field the word of `t` shifts. -/
def nfHalfW : BitVec 64 := 0x3fe0000000000000#64

/-! ## The Lean model -/

/-- `t = a·INV + SH`. -/
def nfT (a : Binary64) : Binary64 := a * f64w nfInv + f64w wSH52

/-- `r = a - (t - SH)·LN2`. -/
def nfR (a : Binary64) : Binary64 := a - (nfT a - f64w wSH52) * f64w nfLn2

/-- `n·2^52` modulo `2^64`, from the word of `t`. -/
def nfK (a : Binary64) : BitVec 64 := bits64 (nfT a) <<< 52

/-- `hi = 2^(n-1)`. -/
def nfHi (a : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (nfK a + nfHalfW).toNat

/-- `lo = 2^(-n-1)`. -/
def nfLo (a : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (nfHalfW - nfK a).toNat

/-- `cosh r`'s polynomial, on `r`, `s = r·r` and `s2 = s·s`. -/
def nfCP (s s2 : Binary64) : Binary64 :=
  (f64w wOne64 + s * f64w nfC2) + s2 * (f64w nfC4 + s * f64w nfC6)

/-- `sinh r`'s polynomial. -/
def nfSP (r s s2 : Binary64) : Binary64 :=
  r + (r * s) * ((f64w nfS3 + s * f64w nfS5) + s2 * f64w nfS7)

/-- `A = hi - lo`, about `sinh(n·log 2)`. -/
def nfA (a : Binary64) : Binary64 := nfHi a - nfLo a

/-- `B = hi + lo`, about `cosh(n·log 2)`. -/
def nfB (a : Binary64) : Binary64 := nfHi a + nfLo a

/-- `C`, about `cosh r`. -/
def nfC (a : Binary64) : Binary64 := nfCP (nfR a * nfR a) (nfR a * nfR a * (nfR a * nfR a))

/-- `S`, about `sinh r`. -/
def nfS (a : Binary64) : Binary64 :=
  nfSP (nfR a) (nfR a * nfR a) (nfR a * nfR a * (nfR a * nfR a))

/-- `sinh a`. -/
def nfSinhA (a : Binary64) : Binary64 := nfA a * nfC a + nfB a * nfS a

/-- `cosh a`. -/
def nfCoshA (a : Binary64) : Binary64 := nfB a * nfC a + nfA a * nfS a

/-- `sinh |x|`, on `ax`, the word of `|x|`. -/
def nfSinhK (ax : BitVec 32) : Binary64 := nfSinhA (ofW ax)

/-- `cosh x`, on `ax`. -/
def nfCoshK (ax : BitVec 32) : Binary64 := nfCoshA (ofW ax)

/-- `tanh |x|`, on `ax`. -/
def nfTanhK (ax : BitVec 32) : Binary64 := nfSinhK ax / nfCoshK ax

/-! ## The program -/

/-- The context of the kernel's values: `[S, C, B, A, s2, s, lo, hi, k, r, t, a, ax, …]`. -/
abbrev nfCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: .f64 :: .f64 ::
    .u32 :: Γ

/-- The kernel, then `body`, in a context `[ax, …]`. -/
def nfKerIR {Γ : List Ty} {t : Ty} (body : Exp (nfCtx Γ) t) : Exp (.u32 :: Γ) t :=
  -- a: [ax]
  .note (.rem "Kernel with no table: a = |x| = n*log 2 + r, n the nearest integer.") <|
    .let_ "a" (.ext (.ofBits (v# 0)))
  -- t: [a, ax]
  (.let_ "t" (.add64 (.mul64 (v# 0) (.f64 nfInv)) (.f64 wSH52))
  -- r: [t, a, ax]
  (.let_ "r" (.sub64 (v# 1) (.mul64 (.sub64 (v# 0) (.f64 wSH52)) (.f64 nfLn2)))
  -- k: [r, t, a, ax]
  (.let_ "k" (.shl (.bits64 (v# 1)) 52)
  -- hi: [k, r, t, a, ax]
  (.note (.rem "\nhi = 2^(n-1) and lo = 2^(-n-1), from the bits of t.") <|
    .let_ "hi" (.ofBits64 (.iadd (v# 0) (.word nfHalfW)))
  -- lo: [hi, k, r, t, a, ax]
  (.let_ "lo" (.ofBits64 (.isub (.word nfHalfW) (v# 1)))
  -- s: [lo, hi, k, r, t, a, ax]
  (.let_ "s" (.mul64 (v# 3) (v# 3))
  -- s2: [s, lo, hi, k, r, t, a, ax]
  (.let_ "s2" (.mul64 (v# 0) (v# 0))
  -- A: [s2, s, lo, hi, k, r, t, a, ax]
  (.note (.rem "A ~ sinh(n*log 2), B ~ cosh(n*log 2); C ~ cosh r, S ~ sinh r.") <|
    .let_ "A" (.sub64 (v# 3) (v# 2))
  -- B: [A, s2, s, lo, hi, k, r, t, a, ax]
  (.let_ "B" (.add64 (v# 4) (v# 3))
  -- C: [B, A, s2, s, lo, hi, k, r, t, a, ax]
  (.let_ "C" (.add64 (.add64 (.f64 wOne64) (.mul64 (v# 3) (.f64 nfC2)))
      (.mul64 (v# 2) (.add64 (.f64 nfC4) (.mul64 (v# 3) (.f64 nfC6)))))
  -- S: [C, B, A, s2, s, lo, hi, k, r, t, a, ax]
  (.let_ "S" (.add64 (v# 8) (.mul64 (.mul64 (v# 8) (v# 4))
      (.add64 (.add64 (.f64 nfS3) (.mul64 (v# 4) (.f64 nfS5))) (.mul64 (v# 3) (.f64 nfS7)))))
  body)))))))))))

/-- `A·C + B·S`, in the context of the kernel's values. -/
def nfSinhB {Γ : List Ty} : Exp (nfCtx Γ) .f64 := .note (.rem "\nsinh a = A*C + B*S.") <|
  .add64 (.mul64 (v# 3) (v# 1)) (.mul64 (v# 2) (v# 0))

/-- `B·C + A·S`. -/
def nfCoshB {Γ : List Ty} : Exp (nfCtx Γ) .f64 := .note (.rem "\ncosh a = B*C + A*S.") <|
  .add64 (.mul64 (v# 2) (v# 1)) (.mul64 (v# 3) (v# 0))

/-- `sinh a`, in a context `[ax, …]`. -/
def nfSinhKIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 := nfKerIR nfSinhB

/-- `cosh a`, in a context `[ax, …]`. -/
def nfCoshKIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 := nfKerIR nfCoshB

/-- `tanh a`, in a context `[ax, …]`. -/
def nfTanhKIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 := nfKerIR (.div64 nfSinhB nfCoshB)

/-- `coshf` around the kernel `ker`, as `Mathri.Sinh.coshfIR` with no exceptions. -/
def nfCoshfIR (ker : Exp [.u32, .u32, .f32] .f64) : Exp [.f32] .f32 :=
  .note (.rem "cosh is even: it depends only on |x| (ax is its bits).") <| .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x42b2d4fd#32))
    (.rnd ker)
    (.note (.rem "\n|x| at least 0x42b2d4fd (about 89.4): overflow to +inf; NaN for NaN.") <|
      .ite (.ult (v# 0) (.word 0x7f800001#32))
      (ovfIR (.ofBits (.word 0x7f800000#32)))
      (.ofBits (.word 0x7fc00000#32)))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

theorem nfSinhKIR_eval {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (nfSinhKIR (Γ := Γ)).evalP pool (.cons ax ρ) = nfSinhK ax := by
  simp only [nfSinhKIR, nfKerIR, nfSinhB, Exp.evalP, Env.get]
  rfl

theorem nfCoshKIR_eval {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (nfCoshKIR (Γ := Γ)).evalP pool (.cons ax ρ) = nfCoshK ax := by
  simp only [nfCoshKIR, nfKerIR, nfCoshB, Exp.evalP, Env.get]
  rfl

theorem nfTanhKIR_eval {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (nfTanhKIR (Γ := Γ)).evalP pool (.cons ax ρ) = nfTanhK ax := by
  simp only [nfTanhKIR, nfKerIR, nfSinhB, nfCoshB, Exp.evalP, Env.get]
  rfl

end

/-- `mathri_sinhf_p0` without FMA, on the kernel `nfSinhK`. -/
def nfSinhfFn (name : String) : Fn1 :=
  ⟨name, oddIR 0x42b2d4fd#32 0x7f800000#32 nfSinhKIR [] .empty ovfIR⟩

/-- `mathri_coshf_p0` without FMA, on the kernel `nfCoshK`. -/
def nfCoshfFn (name : String) : Fn1 := ⟨name, nfCoshfIR nfCoshKIR⟩

/-- `mathri_tanhf_p0` without FMA, on the kernel `nfTanhK`. -/
def nfTanhfFn (name : String) : Fn1 :=
  ⟨name, oddIR 0x41200000#32 0x3f800000#32 nfTanhKIR [] .empty⟩

theorem nfSinhfFn_run (name : String) (x : Binary32) :
    (nfSinhfFn name).run x = sinhfG nfSinhK [] x := by
  unfold nfSinhfFn Fn1.run Exp.eval oddIR
  simp only [Exp.evalP, Env.get, atExIR_eval, nfSinhKIR_eval, decide_eq_true_eq]
  rfl

theorem nfCoshfFn_run (name : String) (x : Binary32) :
    (nfCoshfFn name).run x = coshfG nfCoshK [] x := by
  unfold nfCoshfFn Fn1.run Exp.eval nfCoshfIR
  simp only [Exp.evalP, Env.get, nfCoshKIR_eval, decide_eq_true_eq]
  rfl

theorem nfTanhfFn_run (name : String) (x : Binary32) :
    (nfTanhfFn name).run x = tanhfG nfTanhK [] x := by
  unfold nfTanhfFn Fn1.run Exp.eval oddIR
  simp only [Exp.evalP, Env.get, atExIR_eval, nfTanhKIR_eval, decide_eq_true_eq]
  rfl

end Mathri.Sinh
