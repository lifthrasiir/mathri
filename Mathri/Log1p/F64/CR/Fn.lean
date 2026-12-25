/-
The correctly rounded binary64 `log1p` (`log1p_cr`) as a MathriIR program around its three accurate
paths, and its Lean model. On the word `ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-54 (±0 too)                     x                  RN(log1p x) = x (`lpCR_tiny`)
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite, ax < 2^-26                    the accurate path of the series (`log1p_accurate_small`)
      finite                                Ziv's test on log X + T/X, X + T = 1 + x exactly
          (T/X taken as 0 from |x| ≥ 2^1022 on, where it would underflow, `lpC`)
          (`log1p_p0`'s `Mathri.Log1p.log1pT`, `Mathri.Asinh.asZivN`): the two ends the same
          binary64 → it; else the accurate path for x > 0 (`log1p_accurate`) or x < 0
          (`log1p_accurate_neg`) on x's word
      +∞                                    x
      +NaN                                  NaN
    x = -1                                  -∞                 divide-by-zero
    otherwise (x < -1, -∞, -NaN)            NaN                invalid

The fast branch runs the kernel of the binary64 `log2_cr` once. Without FMA (`nf`), Ziv's test is
`Mathri.Asinh.asnZiv`.
-/
module

public import Mathri.Asinh.F64.CR.FastZiv
public import Mathri.Asinh.F64.CR.NoFma.Ziv
public import Mathri.Log1p.F64.P0.Fn
public import Mathri.Log1p.F64.OnePlus
public import Mathri.Log1p.F64.CR.FastArg

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh FloatLib.Floats

set_option maxRecDepth 8000

/-- The word of `2^-54`: below it, `x`. -/
def lpwTiny : BitVec 64 := 0x3c90000000000000#64

/-- The word of `2^-26`: below it, the series. -/
def lpwSmall : BitVec 64 := 0x3e50000000000000#64

/-! ## The Lean model -/

/-- The fast path's answer when Ziv's test passes, else the accurate path for the sign of `x`. -/
def lpSel (z : Binary64 × Binary64) (accP accN : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if 0 < (F64.bits64 z.1 ^^^ F64.bits64 z.2).toNat then
    if (F64.bits64 x).toNat < 0x8000000000000000 then accP (F64.bits64 x) else accN (F64.bits64 x)
  else z.1

/-- `log1p_cr`, around the accurate paths on the word of `x`: `accP` for `x ≥ 2^-26`, `accN` for
`-1 < x ≤ -2^-26`, `accS` for `2^-54 ≤ |x| < 2^-26`. -/
noncomputable def log1pCRF (nf : Bool) (W : L64Words) (accP accN accS : BitVec 64 → Binary64)
    (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3c90000000000000 then x
  else if (bits64 x).toNat < 0xbff0000000000000 then
    if (absW x).toNat < 0x7ff0000000000000 then
      if (absW x).toNat < 0x3e50000000000000 then accS (bits64 x)
      else lpSel (asZivN nf W (log1pT x).1 (lpC x)) accP accN x
    else if bits64 x = 0x7ff0000000000000#64 then x else d64 wNaN64
  else if bits64 x = 0xbff0000000000000#64 then d64 0xfff0000000000000
  else d64 wNaN64

/-! ## The program -/

/-- Ziv's test and the choice, on `[X, c, T, X, ax, x, ax, ux, x]`. -/
def lpSelIR (nf : Bool) (W : L64Words) (accP accN : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64, .f64, .f64, .f64, .u64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "Ziv's test: [lb, ub] around log(X) + c; if both ends round the same, that is the") <|
  .note (.rem "result, else the accurate path for the sign of x.") <|
  if nf then
  -- [ub, lb, X, c, T, X, ax, x, ax, ux, x]
  .unpack (names := ["lb", "ub"]) (asnZivIR W)
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.ite (.ult (v# 9) (.word 0x8000000000000000#64)) (.let_ "ux" (v# 9) (accP _))
      (.let_ "ux" (v# 9) (accN _)))
    (v# 1))
  else
  -- [A, X, c, …]
  .let_ "A" (.f64 w1024)
  -- [X, A, X, c, …]
  (.let_ "X" (v# 1)
  -- [l, h, X, A, X, c, …]
  (.note (.rem "h + l ~ log2(X).") <|
   .unpack (names := ["h", "l"]) (l64KerIR W)
  -- [rh, l, h, X, A, X, c, …]
  (.note (.rem "Times log(2): rh = h*LnH, t = h*LnL + (h*LnH - rh); add c.") <|
   .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- [t, rh, l, h, X, A, X, c, …]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  -- [m, t, rh, l, h, X, A, X, c, …]
  (.let_ "m" (.add64 (v# 0) (v# 7))
  -- [e, m, t, rh, l, h, X, A, X, c, …]
  (.note (.rem "Error bound e = rh * 2^-63; the ends are rh + (l*LnH + m -+ e).") <|
   .let_ "e" (.mul64 (v# 2) (.f64 wE63))
  -- [lb, e, m, t, rh, l, h, X, A, X, c, …]
  (.let_ "lb" (.add64 (v# 3) (.fma64 (v# 4) (.f64 wLnH) (.sub64 (v# 1) (v# 0))))
  -- [ub, lb, e, m, t, rh, l, h, X, A, X, c, T, X, ax, x, ax, ux, x]
  (.let_ "ub" (.add64 (v# 4) (.fma64 (v# 5) (.f64 wLnH) (.add64 (v# 2) (v# 1))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.ite (.ult (v# 17) (.word 0x8000000000000000#64)) (.let_ "ux" (v# 17) (accP _))
      (.let_ "ux" (v# 17) (accN _)))
    (v# 1))))))))))

/-- `log1p_cr`. -/
def log1pCRIR (nf : Bool) (W : L64Words) (accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] .f64 :=
  .note (.rem "log(1 + x), correctly rounded. ux: bits of x, ax: bits of |x|.") <|
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "|x| < 2^-54 (+-0 too): the result is x.") <|
   .ite (.ult (v# 0) (.word lpwTiny)) (.flag .underflow (v# 2) (v# 2))
    (.note (.rem "\nux < 0xbff0...: x > -1, including +inf and NaNs of positive sign.") <|
     .ite (.ult (v# 1) (.word 0xbff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
        (.note (.rem "|x| < 2^-26: the accurate path by the series.") <|
         .ite (.ult (v# 0) (.word lpwSmall)) (.let_ "ux" (v# 1) (accS _))
          -- [ax, x, ax, ux, x], then [T, X, ax, x, ax, ux, x]
          (.note (.rem "\nX + T = 1 + x exactly, so log(1 + x) = log(X) + c with c ~ T/X.") <|
           .let_ "x" (v# 2) (.let_ "ax" (v# 1) (.unpack (names := ["X", "T"]) log1pTIR
          -- [c, T, X, …], then [X, c, T, X, ax, x, ax, ux, x]
          (.note (.rem "c = T/X, taken as 0 for huge x, where the quotient would underflow.") <|
           .let_ "c" (.ite (.ult (v# 2) (.word 0x7fd0000000000000#64)) (.div64 (v# 0) (v# 1))
            (.f64 wZero64))
          (.let_ "X" (v# 2) (lpSelIR nf W accP accN)))))))
        (.note (.rem "+inf gives +inf, a NaN gives NaN.") <|
         .ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (v# 2)
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))
      (.note (.rem "\nx = -1: -inf, divide-by-zero. x < -1, -inf and -NaN: NaN.") <|
       .ite (.eq (v# 1) (.word 0xbff0000000000000#64))
        (.flag .divByZero (.f64 0) (.ofBits64 (.word 0xfff0000000000000#64)))
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-! ## The program computes the model -/

private theorem lpT_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (log1pTIR (Γ := Γ)).evalP pool
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) (.cons x ρ)) =
      ((log1pT x).1, (log1pT x).2, ()) :=
  log1pTIR_eval pool x ρ

private theorem log1pCRIR_eval (nf : Bool) (W : L64Words)
    {accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accPF accNF accSF : BitVec 64 → Binary64}
    (hP : AccIR64 accP accPF) (hN : AccIR64 accN accNF) (hS : AccIR64 accS accSF) (x : Binary64) :
    (log1pCRIR nf W accP accN accS).eval (.cons x .nil) = log1pCRF nf W accPF accNF accSF x := by
  unfold AccIR64 at hP hN hS
  cases nf
  · unfold Exp.eval log1pCRIR log1pCRF lpSel asZivN asZiv
    simp only [lpSelIR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get,
      decide_eq_true_eq, lpT_eval, Env.pushT, List.reverseAux, l64KerIR_eval, lnHead, hP, hN, hS]
    rfl
  · unfold Exp.eval log1pCRIR log1pCRF lpSel asZivN
    simp only [lpSelIR, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq, lpT_eval,
      Env.pushT, List.reverseAux, asnZivIR_eval, hP, hN, hS]
    rfl

/-- The function an instance names. -/
def log1pCRFn (nf : Bool) (W : L64Words) (accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1D :=
  ⟨name, log1pCRIR nf W accP accN accS⟩

theorem log1pCRFn_run (nf : Bool) (W : L64Words)
    {accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accPF accNF accSF : BitVec 64 → Binary64}
    (hP : AccIR64 accP accPF) (hN : AccIR64 accN accNF) (hS : AccIR64 accS accSF) (name : String)
    (x : Binary64) :
    (log1pCRFn nf W accP accN accS name).run x = log1pCRF nf W accPF accNF accSF x :=
  log1pCRIR_eval nf W hP hN hS x

end Mathri.Log1p
