/-
`mathri_log10p1_p0` with FMA on the kernel of the binary64 `log2_p0` (`Mathri.Log2.l64pKer`, degree 7,
no double-double steps) in place of `cr`'s (`l64KerN`): `mainP`, as `mainT` of
`Mathri.Log10p1.F64.Fn` on the other kernel,

    X + T = 1 + x,  c = RN(T/X),  h + l ≈ log2 X (within (1.1·2^-55 + 2^-80)·|log2 X|),
    rh = h·LH,  tl = fma(l, LH, ((fms(h, LH, rh) + h·LL) + c·C1h)),

and `p0P`, `p0F` on `mainP`: the tiny and small paths and the special values are `p0F`'s.
-/
module

public import Mathri.Log10p1.F64.Fn
public import Mathri.Log2.F64.P0.Fn

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The main path on `log2_p0`'s kernel: `(rh, tl)`. -/
noncomputable def mainP (W : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let c := (log1pT x).2 / (log1pT x).1
  let r := l64pKer W (log1pT x).1 (d64 w1024)
  let rh := r.1 * d64 wLH
  (rh, fmaN false r.2 (d64 wLH) ((fmsN false r.1 (d64 wLH) rh + r.1 * d64 wLL) + c * d64 wC1h))

/-- `mainP` on `[ax, x, …]`. -/
def mainPIR (W : L64Words) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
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
  (.note (.rem "h + l ~ log2(X), by the kernel of log2_p0.") <|
   .unpack (names := ["h", "l"]) (l64pKerIR W)
  -- [rh, l, h, X, a, c, …]
  (.note (.rem "Multiply by log10(2) = LH + LL: rh = h*LH, tl collects the rest and c/ln 10.") <|
   .let_ "rh" (.mul64 (v# 1) (.f64 wLH))
  (.tcons (v# 0) (.tcons (fmaNIR false (v# 1) (.f64 wLH)
    (.add64 (.add64 (fmsNIR false (v# 2) (.f64 wLH) (v# 0)) (.mul64 (v# 2) (.f64 wLL)))
      (.mul64 (v# 5) (.f64 wC1h)))) .tnil)))))))

theorem mainPIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) :
    (mainPIR W).evalP pool (.cons (absW x) (.cons x ρ)) = ((mainP W x).1, (mainP W x).2, ()) := by
  simp only [mainPIR, mainP, Exp.evalP, Env.get, log1pTIR_eval, l64pKerIR_eval, Env.pushT,
    List.reverseAux, fmsNIR_eval, fmaNIR_eval]

/-- The faithful `log10p1` with FMA on `log2_p0`'s kernel. -/
noncomputable def p0P (W : L64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3c30000000000000 then x * d64 wC1h
  else if (absW x).toNat < 0x3e10000000000000 then (smallT false x).1 + (smallT false x).2
  else if (bits64 x).toNat < 0xbff0000000000000 then
    if (absW x).toNat < 0x7ff0000000000000 then (mainP W x).1 + (mainP W x).2
    else if bits64 x = 0x7ff0000000000000#64 then x else d64 wNaN64
  else if bits64 x = 0xbff0000000000000#64 then d64 0xfff0000000000000
  else d64 wNaN64

/-- `p0P` as a program. -/
def p0PIR (W : L64Words) : Exp [.f64] .f64 :=
  .note (.rem "log10(1 + x), faithfully rounded. ux: bits of x, ax: bits of |x|.") <|
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "\n|x| < 2^-60: x/ln 10") <|
   .ite (.ult (v# 0) (.word 0x3c30000000000000#64)) (.mul64 (v# 2) (.f64 wC1h))
  (.ite (.ult (v# 0) (.word 0x3e10000000000000#64))
    (.note (.rem "\n|x| < 2^-30: the series") <|
     .let_ "x" (v# 2) (.unpack (names := ["rh", "tl"]) (smallTIR false) (.add64 (v# 1) (v# 0))))
  (.note (.rem "\nux < 0xbff0...: x > -1, including +inf and NaNs of positive sign.") <|
   .ite (.ult (v# 1) (.word 0xbff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.let_ "x" (v# 2) (.let_ "ax" (v# 1) (.unpack (names := ["rh", "tl"]) (mainPIR W)
        (.add64 (v# 1) (v# 0)))))
      (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (v# 2)
        (.ofBits64 (.word 0x7ff8000000000000#64))))
    (.note (.rem "\nx = -1: -inf. x < -1, -inf and NaNs of negative sign: NaN.") <|
     .ite (.eq (v# 1) (.word 0xbff0000000000000#64))
      (.ofBits64 (.word 0xfff0000000000000#64))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))

theorem p0PIR_eval (W : L64Words) (x : Binary64) : (p0PIR W).eval (.cons x .nil) = p0P W x := by
  unfold Exp.eval p0PIR p0P
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, smallTIR_eval, Env.pushT, List.reverseAux]
  rw [mainPIR_eval]
  rfl

/-- The function an instance names. -/
def p0PFn (W : L64Words) (name : String) : Fn1D := ⟨name, p0PIR W⟩

theorem p0PFn_run (W : L64Words) (name : String) (x : Binary64) : (p0PFn W name).run x = p0P W x :=
  p0PIR_eval W x

end Mathri.Log10p1
