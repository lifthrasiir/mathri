/-
The correctly rounded binary64 `log10p1` (`log10p1_cr`) as a MathriIR program around its accurate
paths, and its Lean model, with FMA or without (`nf`: only the fast path changes). On the word `ux`
of `x` and `ax`, that of `|x|`:

    ax < 2^-53:  ±0 → x;  ax < 3·2^-1022 → log10p1_accurate_sub;  else log10p1_accurate_tiny
                 (flagged as underflow on the result, or on x when it is ±0: inexact, and
                 underflow below 2^-1022)
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite, x = 10^k - 1 (k ≤ 15)          k, exactly (`l1pPowT`, `l1pPowK`)
      finite, x ≥ 2^1020                     log10p1_accurate, flagged inexact (on the fast path,
                                            T/X·C1h would underflow)
      finite                                Ziv's test on rh + tl of `log10p1_p0`'s evaluations
          (`smallT` below 2^-30, else `mainT`) with the margin rh·2^-62 (`zivEnds`): the two ends
          the same binary64 → it; else the accurate path on x's word: log10p1_accurate_small
          (ax < 2^-26), log10p1_accurate (x > 0), log10p1_accurate_neg (x < 0)
      +∞                                    x
      +NaN                                  NaN
    x = -1                                  -∞                 divide-by-zero
    otherwise (x < -1, -∞, -NaN)            NaN                invalid
-/
module

public import Mathri.Log10p1.F64.Fn
public import Mathri.Log10p1.F64.CR.Pow
public import Mathri.Log10p1.F64.CR.Ziv
public import Mathri.Log2.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 8000

/-! ## The Lean model -/

/-- The fast path's `(rh, tl)`. -/
noncomputable def crT (nf : Bool) (W : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < 0x3e10000000000000 then smallT nf x else mainT nf W x

/-- The fast path's answer when Ziv's test passes, else the accurate path. -/
def crSel (z : Binary64 × Binary64) (accP accN accS : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 :=
  if 0 < (bits64 z.1 ^^^ bits64 z.2).toNat then
    if (absW x).toNat < 0x3e50000000000000 then accS (bits64 x)
    else if (bits64 x).toNat < 0x8000000000000000 then accP (bits64 x) else accN (bits64 x)
  else z.1

/-- `log10p1_cr`, around the accurate paths on the word of `x`. -/
noncomputable def crF (nf : Bool) (W : L64Words) (accP accN accS accSub accT : BitVec 64 → Binary64)
    (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3ca0000000000000 then
    if absW x = 0#64 then x
    else if (absW x).toNat < 0x0030000000000000 then accSub (bits64 x) else accT (bits64 x)
  else if (bits64 x).toNat < 0xbff0000000000000 then
    if (absW x).toNat < 0x7ff0000000000000 then
      if l1pPowT.getD (l1pPowI (bits64 x)) 0 = bits64 x then
        ExecFloat.Binary.ofNatBits (l1pPowK.getD (l1pPowI (bits64 x)) 0).toNat
      else if (absW x).toNat < 0x7fb0000000000000 then
        crSel (zivEnds (crT nf W x).1 (crT nf W x).2) accP accN accS x
      else accP (bits64 x)
    else if bits64 x = 0x7ff0000000000000#64 then x else d64 wNaN64
  else if bits64 x = 0xbff0000000000000#64 then d64 0xfff0000000000000
  else d64 wNaN64

/-! ## The program -/

/-- `log10p1_cr`. -/
def crIR (nf : Bool) (W : L64Words) (accP accN accS accSub accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] .f64 :=
  .note (.rem "log10(1 + x), correctly rounded. ux: bits of x, ax: bits of |x|.") <|
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "\n|x| < 2^-53: +-0 gives x; else a separate routine for tiny x, one of them for") <|
   .note (.rem "|x| < 3*2^-1022, where the result may be subnormal.") <|
   .ite (.ult (v# 0) (.word 0x3ca0000000000000#64))
    (.ite (.eq (v# 0) (.word 0#64)) (v# 2)
      (.let_ "r" (.ite (.ult (v# 0) (.word 0x0030000000000000#64)) (.let_ "ux" (v# 1) (accSub _))
          (.let_ "ux" (v# 1) (accT _)))
        -- [r, ax, ux, x]: underflow on r, or on x when r = ±0 (x subnormal then)
        (.note (.rem "Flag underflow and inexact; test x instead of r when r is +-0.") <|
         .flag .underflow
          (.ite (.eq (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64))
          (v# 3) (v# 0)) (v# 0))))
  (.note (.rem "\nux < 0xbff0...: x > -1, including +inf and NaNs of positive sign.") <|
   .ite (.ult (v# 1) (.word 0xbff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.note (.rem "Exact cases x = 10^k - 1 (k <= 15): the result is k. The tables are indexed") <|
       .note (.rem "by the top 12 bits of x.") <|
       .ite (.eq (.table "" l1pPowT (.trunc (.shr (v# 1) 52))) (v# 1))
        (.ofBits64 (.table "" l1pPowK (.trunc (.shr (v# 1) 52))))
        (.ite (.ult (v# 0) (.word 0x7fb0000000000000#64))
        -- [tl, rh, ax, ux, x]
        (.note (.rem "\nFast path: rh + tl ~ log10(1 + x), by the series below 2^-30.") <|
         .unpack (names := ["rh", "tl"])
          (.ite (.ult (v# 0) (.word 0x3e10000000000000#64)) (.let_ "x" (v# 2) (smallTIR nf))
            (.let_ "x" (v# 2) (.let_ "ax" (v# 1) (mainTIR nf W))))
        -- [e, tl, rh, ax, ux, x]
        (.note (.rem "Ziv's test: e = rh*2^-62 bounds the error. If both ends rh + (tl -+ e)") <|
         .note (.rem "round to the same number, it is the result.") <|
         .let_ "e" (.mul64 (v# 1) (.f64 wZ62))
        -- [lb, e, tl, rh, ax, ux, x]
        (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
        -- [ub, lb, e, tl, rh, ax, ux, x]
        (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
        (.note (.rem "The ends differ: the accurate path, one for |x| < 2^-26, x > 0 or x < 0.") <|
         .ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
          (.ite (.ult (v# 5) (.word 0x3e50000000000000#64)) (.let_ "ux" (v# 6) (accS _))
            (.ite (.ult (v# 6) (.word 0x8000000000000000#64)) (.let_ "ux" (v# 6) (accP _))
              (.let_ "ux" (v# 6) (accN _))))
          (v# 1))))))
        -- x ≥ 2^1020: the accurate path, flagged inexact (the fast path's T/X would underflow)
        (.note (.rem "\nx >= 2^1020: the accurate path, flagged inexact (else") <|
         .note (.rem "the fast path's T/X/ln 10 would underflow).") <|
         .let_ "r" (.let_ "ux" (v# 1) (accP _)) (.flag .underflow (v# 0) (v# 0)))))
      (.note (.rem "+inf gives +inf, a NaN gives NaN.") <|
       .ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (v# 2)
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))
    (.note (.rem "\nx = -1: -inf, divide-by-zero. x < -1, -inf and NaNs of negative sign: NaN.") <|
     .ite (.eq (v# 1) (.word 0xbff0000000000000#64))
      (.flag .divByZero (.f64 0) (.ofBits64 (.word 0xfff0000000000000#64)))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-! ## The program computes the model -/

private theorem crIR_eval (nf : Bool) (W : L64Words)
    {accP accN accS accSub accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accPF accNF accSF accSubF accTF : BitVec 64 → Binary64}
    (hP : AccIR64 accP accPF) (hN : AccIR64 accN accNF) (hS : AccIR64 accS accSF)
    (hSub : AccIR64 accSub accSubF) (hT : AccIR64 accT accTF) (x : Binary64) :
    (crIR nf W accP accN accS accSub accT).eval (.cons x .nil) =
      crF nf W accPF accNF accSF accSubF accTF x := by
  unfold AccIR64 at hP hN hS hSub hT
  have hTl : l1pPowT.length = 64 := rfl
  have hKl : l1pPowK.length = 64 := rfl
  unfold Exp.eval crIR crF crSel crT zivEnds
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, Env.pushT, List.reverseAux, hP, hN, hS, hSub, hT,
    hTl, hKl, l1pPowI]
  by_cases h1 : (absW x).toNat < 0x3e10000000000000
  · have h1' : BitVec.toNat (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) <
        (0x3e10000000000000#64).toNat := h1
    simp only [h1, h1', ↓reduceIte, smallTIR_eval]; rfl
  · have h1' : ¬ BitVec.toNat (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) <
        (0x3e10000000000000#64).toNat := h1
    simp only [h1, h1', ↓reduceIte, mainTIR_eval]; rfl

/-- The function an instance names. -/
def crFn (nf : Bool) (W : L64Words) (accP accN accS accSub accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1D :=
  ⟨name, crIR nf W accP accN accS accSub accT⟩

theorem crFn_run (nf : Bool) (W : L64Words)
    {accP accN accS accSub accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accPF accNF accSF accSubF accTF : BitVec 64 → Binary64}
    (hP : AccIR64 accP accPF) (hN : AccIR64 accN accNF) (hS : AccIR64 accS accSF)
    (hSub : AccIR64 accSub accSubF) (hT : AccIR64 accT accTF) (name : String) (x : Binary64) :
    (crFn nf W accP accN accS accSub accT name).run x = crF nf W accPF accNF accSF accSubF accTF x :=
  crIR_eval nf W hP hN hS hSub hT x

end Mathri.Log10p1
