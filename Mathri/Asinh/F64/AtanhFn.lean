/-
The binary64 `atanh_p0` as a MathriIR program, and its Lean model. On `a = |x|` (its word
`ax = bits(x) & 0x7fff…`), the sign of `x` put back at the end:

    ax < 0x3e50000000000000 (a < 2^-26, ±0 too)  → x                      atanh a = a + a³/3 + …
    ax < 0x3ff0000000000000 (a < 1)              → log(q + ql)·0.5        q + ql ≈ (1 + a)/(1 - a)
    ax = 0x3ff0000000000000 (a = 1)              → ±∞
    otherwise (a > 1, ±∞, NaN)                   → NaN

The logarithm runs a kernel `K x c ≈ log x + c` (`lnDD`, `Mathri.Asinh.F64.Kernel`) on the
double-double of `Mathri.Asinh.F64.AtanhRed`: `atanh_p0` runs `Mathri.Log1p.lnAddP`, on the kernel
of `log2_p0`. The program needs FMA.
-/
module

public import Mathri.Asinh.F64.Kernel
public import Mathri.Asinh.F64.AtanhRed
public import Mathri.Atan.F64.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-- The word of `0.5`. -/
def wHalfAt : Nat := 0x3fe0000000000000

/-- The word of `+∞`. -/
def wInfAt : Nat := 0x7ff0000000000000

/-! ## The Lean model -/

/-- `atanh a` on the kernel `K`, for a finite `2^-26 ≤ a < 1`. -/
def atanhKF (K : Binary64 → Binary64 → Binary64) (a : Binary64) : Binary64 :=
  lnDD K (atanhT false a).1 (atanhT false a).2 * d64 wHalfAt

/-- `atanh` on the kernel `K`. -/
def atanh64F (K : Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.F64.absW x).toNat < 0x3ff0000000000000 then
    if (Mathri.F64.absW x).toNat < 0x3e50000000000000 then x
    else Mathri.F64.a64Sgn (atanhKF K (F64.d64 (Mathri.F64.absW x).toNat)) x
  else if (Mathri.F64.absW x).toNat < 0x3ff0000000000001 then Mathri.F64.a64Sgn (d64 wInfAt) x
  else d64 Mathri.F64.wNaN64

/-! ## The program -/

/-- `atanh a` on the kernel program `KIR`, on `[a, …]`. -/
def atanhKIR (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 (.unpack (names := ["ql", "q"]) (atanhTIR false) (lnDDIR KIR)) (.f64 wHalfAt)

/-- `atanh` on the kernel program `KIR`. -/
def atanh64IR (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "atanh(x): atanh|x| = log((1 + |x|)/(1 - |x|))/2, then the sign of x") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.note (.rem "|x| < 2^-26, +-0 too: atanh(x) = x + x^3/3 + ... rounds to x") <|
    .ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
      (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0)) (atanhKIR KIR)))
        (.and (v# 1) (.word 0x8000000000000000#64)))))
    (.note (.rem "|x| = 1: +-infinity; |x| > 1, infinities and NaN: NaN") <|
    .ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.xor (.word 0x7ff0000000000000#64) (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-! ## The program computes the model -/

private theorem atanhKIR_eval {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (pool : Nat → Binary32)
    {Γ : List Ty} (a : Binary64) (ρ : Env Γ) : (atanhKIR KIR).evalP pool (.cons a ρ) = atanhKF K a := by
  simp only [atanhKIR, Exp.evalP, atanhTIR_eval, Env.pushT, List.reverseAux, lnDDIR_eval hK,
    atanhKF]

private theorem atanh64IR_eval {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (x : Binary64) :
    (atanh64IR KIR).eval (.cons x .nil) = atanh64F K x := by
  unfold Exp.eval atanh64IR atanh64F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, atanhKIR_eval hK]
  rfl

/-- The function an instance names. -/
def atanh64Fn (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) (name : String) : Fn1D := ⟨name, atanh64IR KIR⟩

theorem atanh64Fn_run {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (name : String) (x : Binary64) :
    (atanh64Fn KIR name).run x = atanh64F K x := atanh64IR_eval hK x

end Mathri.Asinh
