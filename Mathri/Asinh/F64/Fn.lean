/-
The binary64 `asinh_p0` as a MathriIR program, and its Lean model. On `a = |x|` (its word
`ax = bits(x) & 0x7fff…`), the sign of `x` put back at the end:

    ax ≥ 0x7ff0000000000000 (∞, NaN)    → x
    a < 2^-26 (±0 and subnormals too)   → x                         asinh a = a·(1 - a²/6 + …)
    a < 2^25                            → log(th + tl)              th + tl ≈ a + √(1 + a²)
    otherwise                           → log a + RN(log 2)         asinh a = log(2a) + O(a^-2)

Both logarithms run a kernel `K x c ≈ log x + c` once (`Mathri.Asinh.F64.Kernel`), on
`(x, c) = (th, tl/th)` (`lnDD`) or `(a, LH)`: `asinh_p0` runs `Mathri.Log1p.lnAddP`, on the kernel
of `log2_p0`. The program needs FMA.
-/
module

public import Mathri.Asinh.F64.Kernel
public import Mathri.Asinh.F64.Red
public import Mathri.Atan.F64.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-- The word of `2^25`: from it up, `log(2a)`. -/
def wBig : BitVec 64 := 0x4180000000000000#64

/-- The word of `2^-26`: below it, `x` itself. -/
def wTiny : BitVec 64 := 0x3e50000000000000#64

/-! ## The Lean model -/

/-- The arguments `(c, x)` of `lnAddF` for `asinh a`. -/
def asinhArg (a : Binary64) : Binary64 × Binary64 :=
  if (F64.bits64 a).toNat < wBig.toNat then ((asinhT false a).2 / (asinhT false a).1, (asinhT false a).1)
  else (d64 wLnH, a)

/-- `asinh a` on the kernel `K`, for a finite `a ≥ 2^-26`. -/
def asinhKF (K : Binary64 → Binary64 → Binary64) (a : Binary64) : Binary64 :=
  K (asinhArg a).2 (asinhArg a).1

/-- `asinh` on the kernel `K`. -/
def asinh64F (K : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.F64.absW x).toNat < 0x7ff0000000000000 then
    if (Mathri.F64.absW x).toNat < wTiny.toNat then x
    else Mathri.F64.a64Sgn (asinhKF K (F64.d64 (Mathri.F64.absW x).toNat)) x
  else x

/-! ## The program -/

/-- The arguments `(c, x)`, on `[a, …]`. -/
def asinhArgIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Arguments (c, X) with asinh(a) ~= log(X) + c.\nBelow 2^25: X = th, c = tl/th where \
      th + tl ~= a + sqrt(1 + a^2).\nFrom 2^25 up: X = a, c = log 2, since asinh(a) = log(2a) + \
      O(a^-2).") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, a, …]
    (.unpack (names := ["tl", "th"]) (asinhTIR false) (.tcons (.div64 (v# 1) (v# 0)) (.tcons
      (v# 0) .tnil)))
    (.tcons (.f64 wLnH) (.tcons (v# 0) .tnil))

/-- `asinh a` on the kernel program `KIR`, on `[a, …]`. -/
def asinhKIR (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["c", "X"]) asinhArgIR KIR

/-- `asinh` on the kernel program `KIR`. -/
def asinh64IR (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "asinh(x): compute asinh|x| and put the sign of x back") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "|x| < 2^-26, +-0 and subnormals too: asinh(x) rounds to x") <|
    .ite (.ult (v# 0) (.word wTiny)) (.flag .underflow (v# 2) (v# 2))
      (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0)) (asinhKIR KIR)))
        (.and (v# 1) (.word 0x8000000000000000#64)))))
    (.note (.rem "Infinities and NaN are returned as they are") <| v# 2)))

/-! ## The program computes the model -/

private theorem asinhArgIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    asinhArgIR.evalP pool (.cons a ρ) = ((asinhArg a).1, (asinhArg a).2, ()) := by
  unfold asinhArgIR asinhArg
  by_cases h : (F64.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, asinhTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem asinhKIR_eval {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (pool : Nat → Binary32)
    {Γ : List Ty} (a : Binary64) (ρ : Env Γ) : (asinhKIR KIR).evalP pool (.cons a ρ) = asinhKF K a := by
  simp only [asinhKIR, Exp.evalP, asinhArgIR_eval, Env.pushT, List.reverseAux, asinhKF]
  exact hK pool _ _ _

private theorem asinh64IR_eval {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (x : Binary64) :
    (asinh64IR KIR).eval (.cons x .nil) = asinh64F K x := by
  unfold Exp.eval asinh64IR asinh64F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, asinhKIR_eval hK]
  rfl

/-- The function an instance names. -/
def asinh64Fn (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) (name : String) : Fn1D := ⟨name, asinh64IR KIR⟩

theorem asinh64Fn_run {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (name : String) (x : Binary64) :
    (asinh64Fn KIR name).run x = asinh64F K x := asinh64IR_eval hK x

end Mathri.Asinh
