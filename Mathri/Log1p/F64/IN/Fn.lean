/-
The binary64 `log1p_in` (`mathri_log1p_in`) as a MathriIR program, and its Lean model. On the word
`ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-54 (±0 too)                     endsSF(x, ax + 2^63): log(1 + x) < x for x ≠ 0, and
                                            RN(log(1 + x)) = x: [x⁻, x] (`[x, x]` at ±0)
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                                z = a strict truncation of log(1 + x), then
                                            endsSF(z, bits(z)): [RZ, the next away from zero]
        ax < 2^-26                          z = the series path (`log1p_accurate_small_in`)
        otherwise                           z = `asinh_in`'s fast path (`Mathri.Asinh.arInZN`, the
                                            hot C function `log1p_in_step`) on `log1p_cr`'s
                                            `(X, c)` (X + T = 1 + x, c = T/X) when finite, else the
                                            accurate path for x > 0 (`log1p_accurate_in`) or x < 0
                                            (`log1p_accurate_neg_in`)
      +∞                                    [+∞, +∞]
      +NaN                                  [NaN, NaN]
    x = -1                                  [-∞, -∞]           divide-by-zero
    otherwise (x < -1, -∞, -NaN)            [NaN, NaN]         invalid

Without FMA (`nf`), the fast path is `asinh_in`'s FMA-free one (`log1p_in_step_nf`).
-/
module

public import Mathri.Asinh.F64.IN.Fn
public import Mathri.Log1p.F64.CR.Fn

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.Asinh Mathri.NoFma FloatLib.Floats
open Mathri.Tan (zStepIR zStepIR_eval)

set_option maxRecDepth 8000

/-! ## The Lean model -/

/-- The truncation `z` of `log(1 + x)`, for a finite `x > -1` with `|x| ≥ 2^-54`: the series path
`accS` below `2^-26`, else the fast path when finite, else the accurate path for the sign of `x`. -/
noncomputable def lpInZF (nf : Bool) (W : L64Words) (accP accN accS : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 :=
  if (absW x).toNat < 0x3e50000000000000 then accS (bits64 x)
  else if finW (arInZN nf W (log1pT x).1 (lpC x)) then arInZN nf W (log1pT x).1 (lpC x)
  else if (bits64 x).toNat < 0x8000000000000000 then accP (bits64 x) else accN (bits64 x)

/-- `log1p_in`. -/
noncomputable def log1pInF (nf : Bool) (W : L64Words) (accP accN accS : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x).toNat < 0x3c90000000000000 then endsSF x (absW x + 0x8000000000000000#64)
  else if (bits64 x).toNat < 0xbff0000000000000 then
    if (absW x).toNat < 0x7ff0000000000000 then
      endsSF (lpInZF nf W accP accN accS x) (bits64 (lpInZF nf W accP accN accS x))
    else if bits64 x = 0x7ff0000000000000#64 then (x, x) else nan2
  else if bits64 x = 0xbff0000000000000#64 then (d64 0xfff0000000000000, d64 0xfff0000000000000)
  else nan2

/-! ## The program -/

/-- `z`, on `[ax, ux, x]`. -/
def lpZIR (nf : Bool) (W : L64Words) (accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word lpwSmall))
    (.note (.rem "\n|x| < 2^-26: the series.") (.let_ "ux" (v# 1) (accS _)))
    -- [ax, x, ax, ux, x], then [T, X, ax, x, ax, ux, x]
    (.let_ "x" (v# 2) (.let_ "ax" (v# 1) (.note (.rem "\n1 + x = X + T exactly.")
    <| .unpack (names := ["X", "T"]) log1pTIR
    -- [c, T, X, …], then [X, c, T, X, ax, x, ax, ux, x]
    (.note (.rem "log(1 + x) = log(X) + c with c = T/X (0 for X >= 2^1022).")
    <| .let_ "c"
      (.ite (.ult (v# 2) (.word 0x7fd0000000000000#64)) (.div64 (v# 0) (v# 1)) (.f64 wZero64))
    (.let_ "X" (v# 2)
    -- [z0, X, c, T, X, ax, x, ax, ux, x]
    (.note (.rem "Fast path: log(X) + c stepped toward zero; infinite where it cannot decide.")
    <| .let_ "z0" (arZIRN nf "log1p_in_step" false W)
      (.ite finIR (v# 0)
        (.note (.rem "Fallback: the accurate path for the sign of x.")
          (.ite (.ult (v# 8) (.word 0x8000000000000000#64)) (.let_ "ux" (v# 8) (accP _))
            (.let_ "ux" (v# 8) (accN _)))))))))))

/-- `log1p_in`. -/
def log1pInIR (nf : Bool) (W : L64Words) (accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "[lo, hi] around log1p(x): log1p(x) truncated")
    <| .note (.rem "toward zero, and the next double away from zero.")
  <| .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word lpwTiny))
    (.note (.rem "|x| < 2^-54: log1p(x) < x (for x != 0) rounds")
      <| .note (.rem "to x, so the ends are next(x, -inf) and x.")
      (.let_ "x" (v# 2) (.let_ "e" (.iadd (v# 1) (.word 0x8000000000000000#64)) endsSIR)))
    (.ite (.ult (v# 1) (.word 0xbff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
        (.note (.rem "\nFinite x > -1: z, a strict truncation of")
          <| .note (.rem "log1p(x); z itself gives the direction.")
          (.let_ "z" (lpZIR nf W accP accN accS) (.let_ "e" (.bits64 (v# 0)) endsSIR)))
        (.note (.rem "\n+inf gives +inf; a NaN with sign bit 0 gives NaN.")
          <| .ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (.tcons (v# 2) (.tcons (v# 2) .tnil))
          (.flag .invalid (v# 2) nan2IR)))
      (.note (.rem "\nx = -1 gives -inf (pole); x < -1, -inf and negative NaN give NaN.")
        <| .ite (.eq (v# 1) (.word 0xbff0000000000000#64))
        (.flag .divByZero (.f64 0)
          (.let_ "ninf" (.ofBits64 (.word 0xfff0000000000000#64))
            (.tcons (v# 0) (.tcons (v# 0) .tnil))))
        (.flag .invalid (v# 2) nan2IR)))))

/-! ## The program computes the model -/

set_option maxRecDepth 10000 in
private theorem lpZStep_eval (W : L64Words) {Γ : List Ty} (X c : Binary64) (ρ : Env Γ) :
    (arZIR "log1p_in_step" false W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons X (.cons c ρ)) = arInZ W X c := by
  simp only [arZIR, Bool.false_eq_true, ↓reduceIte]
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerIR_eval]
  refine (zStepIR_eval _ _).trans ?_
  simp only [Env.get]
  unfold arInZ arInParts
  rfl

set_option maxRecDepth 10000 in
private theorem lpnZStep_eval (W : L64Words) {Γ : List Ty} (X c : Binary64) (ρ : Env Γ) :
    (arnZIR "log1p_in_step_nf" false W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons X (.cons c ρ)) = arnInZ W X c := by
  simp only [arnZIR, Bool.false_eq_true, ↓reduceIte]
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64dKerIR_eval, hiIR]
  refine (zStepIR_eval _ _).trans ?_
  simp only [Env.get]
  unfold arnInZ arnInParts lnHeadD hi hiWord
  rfl

private theorem lpZStepN_eval (nf : Bool) (W : L64Words) {Γ : List Ty} (X c : Binary64)
    (ρ : Env Γ) :
    (arZIRN nf "log1p_in_step" false W).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons X (.cons c ρ)) = arInZN nf W X c := by
  cases nf
  · simp only [arZIRN, arInZN, Bool.false_eq_true, ↓reduceIte]
    exact lpZStep_eval W X c ρ
  · simp only [arZIRN, arInZN, ↓reduceIte]
    exact lpnZStep_eval W X c ρ

private theorem lpT_eval' {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (log1pTIR (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) (.cons x ρ)) =
      ((log1pT x).1, (log1pT x).2, ()) :=
  log1pTIR_eval _ x ρ

set_option maxRecDepth 20000 in
theorem log1pInIR_eval (nf : Bool) (W : L64Words)
    {accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accPF accNF accSF : BitVec 64 → Binary64}
    (hP : AccIR64 accP accPF) (hN : AccIR64 accN accNF) (hS : AccIR64 accS accSF) (x : Binary64) :
    (log1pInIR nf W accP accN accS).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((log1pInF nf W accPF accNF accSF x).1, (log1pInF nf W accPF accNF accSF x).2, ()) := by
  unfold AccIR64 at hP hN hS
  unfold log1pInF lpInZF finW nan2
  simp only [log1pInIR, nan2IR, lpZIR, finIR, Exp.evalP, Env.get, decide_eq_true_eq, lpT_eval', Env.pushT,
    List.reverseAux, lpZStepN_eval, hP, hN, hS, endsSIR_eval, BitVec.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow, bits64, d64, absW, lpC, lpwTiny, lpwSmall]
  split_ifs <;> rfl

/-- The function an instance names. -/
def log1pInFn (nf : Bool) (W : L64Words) (accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1DI :=
  ⟨name, log1pInIR nf W accP accN accS⟩

theorem log1pInFn_run (nf : Bool) (W : L64Words)
    {accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accPF accNF accSF : BitVec 64 → Binary64}
    (hP : AccIR64 accP accPF) (hN : AccIR64 accN accNF) (hS : AccIR64 accS accSF) (name : String)
    (x : Binary64) :
    (log1pInFn nf W accP accN accS name).run x = log1pInF nf W accPF accNF accSF x := by
  unfold log1pInFn Fn1DI.run Exp.eval
  rw [log1pInIR_eval nf W hP hN hS x]

end Mathri.Log1p
