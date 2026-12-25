/-
The binary64 `log10p1` as MathriIR programs, and their Lean models, with FMA or without (`nf`): two
double-double evaluations `rh + tl ≈ log10(1 + x)` and the faithful program around them.

* `smallT` (`|x| < 2^-30`), the series to degree 3:

      rh = x·C1h,  tl = fms(x, C1h, rh) + x·(C1l + x·(C2 + x·C3))

  `C1h + C1l ≈ 1/ln 10`, `C2 ≈ -1/(2 ln 10)`, `C3 ≈ 1/(3 ln 10)`; `fms(x, C1h, rh) = x·C1h - rh`
  exactly (an FMA, or Dekker's product).
* `mainT`: `X + T = 1 + x` exactly (`Mathri.Log1p.log1pT`), `c = RN(T/X) ≈ log(1 + T/X)`, and
  `log2`'s kernel `h + l ≈ log2 X` (`Mathri.Log2.l64KerN`), then the product by `LH + LL ≈ log10 2`:

      rh = h·LH,  tl = fma(l, LH, ((fms(h, LH, rh) + h·LL) + c·C1h))

  (without FMA, `fma(a, b, c)` is `a·b + c`).
* `p0F`, the faithful program on the word `ux` of `x` and `ax`, that of `|x|`:

      ax < 2^-60                  x·C1h
      ax < 2^-30                  rh + tl of smallT
      ux < 0xbff0… (x > -1):  finite → rh + tl of mainT;  +∞ → x;  +NaN → NaN
      x = -1                      -∞
      otherwise                   NaN
-/
module

public import Mathri.Log10p1.F64.Consts
public import Mathri.Log1p.F64.OnePlus
public import Mathri.Log2.F64.NoFma.Kernel
public import Mathri.F64.FmaN
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log1p FloatLib.Floats

set_option maxRecDepth 8000

/-! ## The Lean models -/

/-- The series for `|x| < 2^-30`: `(rh, tl)`. -/
noncomputable def smallT (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let rh := x * d64 wC1h
  (rh, fmsN nf x (d64 wC1h) rh + x * (d64 wC1l + x * (d64 wC2d + x * d64 wC3d)))

/-- The main path: `(rh, tl)` from `X + T = 1 + x` and `log2`'s kernel. -/
noncomputable def mainT (nf : Bool) (W : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let c := (log1pT x).2 / (log1pT x).1
  let r := l64KerN nf W (log1pT x).1 (d64 w1024)
  let rh := r.1 * d64 wLH
  (rh, fmaN nf r.2 (d64 wLH) ((fmsN nf r.1 (d64 wLH) rh + r.1 * d64 wLL) + c * d64 wC1h))

/-- The faithful `log10p1`. -/
noncomputable def p0F (nf : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3c30000000000000 then x * d64 wC1h
  else if (absW x).toNat < 0x3e10000000000000 then (smallT nf x).1 + (smallT nf x).2
  else if (bits64 x).toNat < 0xbff0000000000000 then
    if (absW x).toNat < 0x7ff0000000000000 then (mainT nf W x).1 + (mainT nf W x).2
    else if bits64 x = 0x7ff0000000000000#64 then x else d64 wNaN64
  else if bits64 x = 0xbff0000000000000#64 then d64 0xfff0000000000000
  else d64 wNaN64

/-! ## The programs -/

/-- `smallT` on `[x, …]`. -/
def smallTIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Series for |x| < 2^-30: rh + tl ~ log10(1 + x), C1h + C1l ~ 1/ln 10.") <|
  .note (.rem "rh = x*C1h; tl adds the exact error x*C1h - rh and x*(C1l + x*(C2 + x*C3)).") <|
  -- [rh, x, …]
  .let_ "rh" (.mul64 (v# 0) (.f64 wC1h))
  (.tcons (v# 0) (.tcons (.add64 (fmsNIR nf (v# 1) (.f64 wC1h) (v# 0))
    (.mul64 (v# 1) (.add64 (.f64 wC1l) (.mul64 (v# 1) (.add64 (.f64 wC2d)
      (.mul64 (v# 1) (.f64 wC3d))))))) .tnil))

theorem smallTIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) :
    (smallTIR nf).evalP pool (.cons x ρ) = ((smallT nf x).1, (smallT nf x).2, ()) := by
  simp only [smallTIR, smallT, Exp.evalP, Env.get, fmsNIR_eval]

/-- `mainT` on `[ax, x, …]`. -/
def mainTIR (nf : Bool) (W : L64Words) {Γ : List Ty} :
    Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Main path: X + T = 1 + x exactly, so log10(1 + x) = log10(2) * log2(X + T).") <|
  .note (.rem "c = T/X ~ log(1 + T/X) is the correction for T.") <|
  -- [T, X, ax, x, …]
  .unpack (names := ["X", "T"]) log1pTIR
  -- [c, T, X, …]
  (.let_ "c" (.div64 (v# 0) (v# 1))
  -- [a, c, T, X, …]
  (.let_ "a" (.f64 w1024)
  -- [X, a, c, T, X, …]
  (.let_ "X" (v# 3)
  -- [l, h, X, a, c, T, X, …]
  (.note (.rem "h + l ~ log2(X).") <|
   .unpack (names := ["h", "l"]) (l64KerNIR nf W)
  -- [rh, l, h, X, a, c, …]
  (.note (.rem "Multiply by log10(2) = LH + LL: rh = h*LH, tl collects the rest and c/ln 10.") <|
   .let_ "rh" (.mul64 (v# 1) (.f64 wLH))
  (.tcons (v# 0) (.tcons (fmaNIR nf (v# 1) (.f64 wLH)
    (.add64 (.add64 (fmsNIR nf (v# 2) (.f64 wLH) (v# 0)) (.mul64 (v# 2) (.f64 wLL)))
      (.mul64 (v# 5) (.f64 wC1h)))) .tnil)))))))

theorem mainTIR_eval (nf : Bool) (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    (mainTIR nf W).evalP pool (.cons (absW x) (.cons x ρ)) =
      ((mainT nf W x).1, (mainT nf W x).2, ()) := by
  simp only [mainTIR, mainT, Exp.evalP, Env.get, log1pTIR_eval, l64KerNIR_eval, Env.pushT,
    List.reverseAux, fmsNIR_eval, fmaNIR_eval]

/-- The faithful `log10p1`. -/
def p0IR (nf : Bool) (W : L64Words) : Exp [.f64] .f64 :=
  .note (.rem "log10(1 + x), faithfully rounded. ux: bits of x, ax: bits of |x|.") <|
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "\n|x| < 2^-60: x/ln 10") <|
   .ite (.ult (v# 0) (.word 0x3c30000000000000#64)) (.mul64 (v# 2) (.f64 wC1h))
  (.ite (.ult (v# 0) (.word 0x3e10000000000000#64))
    (.note (.rem "\n|x| < 2^-30: the series") <|
     .let_ "x" (v# 2) (.unpack (names := ["rh", "tl"]) (smallTIR nf) (.add64 (v# 1) (v# 0))))
  (.note (.rem "\nux < 0xbff0...: x > -1, including +inf and NaNs of positive sign.") <|
   .ite (.ult (v# 1) (.word 0xbff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.let_ "x" (v# 2) (.let_ "ax" (v# 1) (.unpack (names := ["rh", "tl"]) (mainTIR nf W)
        (.add64 (v# 1) (v# 0)))))
      (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (v# 2)
        (.ofBits64 (.word 0x7ff8000000000000#64))))
    (.note (.rem "\nx = -1: -inf. x < -1, -inf and NaNs of negative sign: NaN.") <|
     .ite (.eq (v# 1) (.word 0xbff0000000000000#64))
      (.ofBits64 (.word 0xfff0000000000000#64))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))

theorem p0IR_eval (nf : Bool) (W : L64Words) (x : Binary64) :
    (p0IR nf W).eval (.cons x .nil) = p0F nf W x := by
  unfold Exp.eval p0IR p0F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, smallTIR_eval, Env.pushT, List.reverseAux]
  rw [mainTIR_eval]
  rfl

/-- The function an instance names. -/
def p0Fn (nf : Bool) (W : L64Words) (name : String) : Fn1D := ⟨name, p0IR nf W⟩

theorem p0Fn_run (nf : Bool) (W : L64Words) (name : String) (x : Binary64) :
    (p0Fn nf W name).run x = p0F nf W x := p0IR_eval nf W x

end Mathri.Log10p1
