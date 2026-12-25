/-
The binary64 `log10p1_in` (`mathri_log10p1_in`) as a MathriIR program, and its Lean model, with FMA
or without (`nf`: only the fast path changes). On the word `ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-53:  ±0                         [x, x]
                 ax < 3·2^-1022             endsSF(z, ux), z = ±⌊|log10p1 x|·2^1074⌋·2^-1074
                                            (`log10p1_accurate_sub_in`): [q, q + 1] or
                                            [-(q + 1), -q], in units of 2^-1074
                 otherwise                  endsSF(z, bits(z)), z = RZ(log10p1 x)
                                            (`log10p1_accurate_tiny_in`)
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite, x = 10^k - 1 (k ≤ 15)          [k, k] (`l1pPowT`, `l1pPowK`)
      finite                                z = a strict truncation of log10p1 x, then
                                            endsSF(z, bits(z)): [RZ, the next away from zero]
          z = `sin_in`'s last step (`Mathri.Sin.zStep`, the hot C function `log10p1_in_step`)
          with the margin 2^-62 on `log10p1_cr`'s fast path `(rh, tl)` (`crT`) when finite, else
          the accurate path on x's word: log10p1_accurate_small_in (ax < 2^-26),
          log10p1_accurate_in (x > 0), log10p1_accurate_neg_in (x < 0)
      +∞                                    [+∞, +∞]
      +NaN                                  [NaN, NaN]
    x = -1                                  [-∞, -∞]           divide-by-zero
    otherwise (x < -1, -∞, -NaN)            [NaN, NaN]         invalid
-/
module

public import Mathri.Log10p1.F64.CR.Fn
public import Mathri.Asinh.F64.IN.Fn
public import Mathri.Tan.F64.IN.FastIR
public import Mathri.F64.EndsSIR

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Asinh FloatLib.Floats
open Mathri.Tan (zStepIR zStepIR_eval)

set_option maxRecDepth 8000

/-! ## The Lean model -/

/-- The fast path: `sin_in`'s last step with the margin `2^-62` on `(rh, tl)`, a strict truncation
of `log10p1 x` or not finite. -/
noncomputable def inZ (nf : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  Mathri.Sin.zStep (d64 wZ62) (crT nf W x).1 (crT nf W x).2

/-- The truncation `z` of `log10p1 x`, for a finite `x > -1` with `|x| ≥ 2^-53` off the exact
cases: the fast path when finite, else the accurate path. -/
noncomputable def lgpInZF (nf : Bool) (W : L64Words) (accP accN accS : BitVec 64 → Binary64)
    (x : Binary64) : Binary64 :=
  if finW (inZ nf W x) then inZ nf W x
  else if (absW x).toNat < 0x3e50000000000000 then accS (bits64 x)
  else if (bits64 x).toNat < 0x8000000000000000 then accP (bits64 x) else accN (bits64 x)

/-- `log10p1_in`. -/
noncomputable def log10p1InF (nf : Bool) (W : L64Words) (accP accN accS accSub accT : BitVec 64 → Binary64)
    (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < 0x3ca0000000000000 then
    if absW x = 0#64 then (x, x)
    else if (absW x).toNat < 0x0030000000000000 then endsSF (accSub (bits64 x)) (bits64 x)
    else endsSF (accT (bits64 x)) (bits64 (accT (bits64 x)))
  else if (bits64 x).toNat < 0xbff0000000000000 then
    if (absW x).toNat < 0x7ff0000000000000 then
      if l1pPowT.getD (l1pPowI (bits64 x)) 0 = bits64 x then
        (ExecFloat.Binary.ofNatBits (l1pPowK.getD (l1pPowI (bits64 x)) 0).toNat,
          ExecFloat.Binary.ofNatBits (l1pPowK.getD (l1pPowI (bits64 x)) 0).toNat)
      else endsSF (lgpInZF nf W accP accN accS x) (bits64 (lgpInZF nf W accP accN accS x))
    else if bits64 x = 0x7ff0000000000000#64 then (x, x) else nan2
  else if bits64 x = 0xbff0000000000000#64 then (d64 0xfff0000000000000, d64 0xfff0000000000000)
  else nan2

/-! ## The program -/

/-- The fast path's `(rh, tl)`, on `[ax, ux, x]`. -/
def crTIR (nf : Bool) (W : L64Words) {Γ : List Ty} : Exp (.u64 :: .u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Fast path: rh + tl ~ log10(1 + x), by the series below 2^-30.") <|
  .ite (.ult (v# 0) (.word 0x3e10000000000000#64)) (.let_ "x" (v# 2) (smallTIR nf))
    (.let_ "x" (v# 2) (.let_ "ax" (v# 1) (mainTIR nf W)))

/-- `z`, on `[ax, ux, x]`. -/
def lgpZIR (nf : Bool) (W : L64Words) (accP accN accS : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  -- [tl, rh, ax, ux, x]
  .unpack (names := ["rh", "tl"]) (crTIR nf W)
  -- [z0, tl, rh, ax, ux, x]
  (.note (.rem "z0: a strict truncation of log10(1 + x) from rh + tl with margin 2^-62, or not") <|
   .note (.rem "finite when the margin cannot decide.") <|
   .let_ "z0" (.call (ps := [.f64, .f64]) (params := ["rh", "tl"]) "log10p1_in_step" .hot
      (zStepIR wZ62)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))
    (.note (.rem "Else the accurate path: |x| < 2^-26, x > 0 or x < 0.") <|
     .ite finIR (v# 0)
      (.ite (.ult (v# 3) (.word 0x3e50000000000000#64)) (.let_ "ux" (v# 4) (accS _))
        (.ite (.ult (v# 4) (.word 0x8000000000000000#64)) (.let_ "ux" (v# 4) (accP _))
          (.let_ "ux" (v# 4) (accN _))))))

/-- `log10p1_in`. -/
def log10p1InIR (nf : Bool) (W : L64Words)
    (accP accN accS accSub accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Interval [lo, hi] enclosing log10(1 + x). ux: bits of x, ax: bits of |x|.") <|
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.note (.rem "\n|x| < 2^-53: +-0 gives [x, x]. Below 3*2^-1022 the magnitude comes in") <|
   .note (.rem "units of 2^-1074, else z = log10(1 + x) rounded toward zero.") <|
   .ite (.ult (v# 0) (.word 0x3ca0000000000000#64))
    (.ite (.eq (v# 0) (.word 0#64)) (.tcons (v# 2) (.tcons (v# 2) .tnil))
      (.ite (.ult (v# 0) (.word 0x0030000000000000#64))
        -- [z, ax, ux, x], then [ux, z, ax, ux, x]
        (.let_ "z" (.let_ "ux" (v# 1) (accSub _)) (.let_ "ux" (v# 2) endsSIR))
        (.let_ "z" (.let_ "ux" (v# 1) (accT _)) (.let_ "uz" (.bits64 (v# 0)) endsSIR))))
    (.note (.rem "\nux < 0xbff0...: x > -1, including +inf and NaNs of positive sign.") <|
     .ite (.ult (v# 1) (.word 0xbff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
        (.note (.rem "Exact cases x = 10^k - 1 (k <= 15): [k, k]. Table index: the top") <|
         .note (.rem "12 bits of x.") <|
         .ite (.eq (.table "" l1pPowT (.trunc (.shr (v# 1) 52))) (v# 1))
          (.let_ "k" (.ofBits64 (.table "" l1pPowK (.trunc (.shr (v# 1) 52))))
            (.tcons (v# 0) (.tcons (v# 0) .tnil)))
          (.note (.rem "z is a strict truncation: the ends are z and the next number") <|
           .note (.rem "away from zero.") <|
           .let_ "z" (lgpZIR nf W accP accN accS) (.let_ "uz" (.bits64 (v# 0)) endsSIR)))
        (.note (.rem "+inf gives [+inf, +inf], a NaN gives [NaN, NaN].") <|
         .ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (.tcons (v# 2) (.tcons (v# 2) .tnil))
          (.flag .invalid (v# 2) nan2IR)))
      (.note (.rem "\nx = -1: [-inf, -inf]. x < -1, -inf and NaNs of negative sign: [NaN, NaN].") <|
       .ite (.eq (v# 1) (.word 0xbff0000000000000#64))
        (.flag .divByZero (.f64 0)
          (.let_ "ninf" (.ofBits64 (.word 0xfff0000000000000#64))
            (.tcons (v# 0) (.tcons (v# 0) .tnil))))
        (.flag .invalid (v# 2) nan2IR)))))

/-! ## The program computes the model -/

private theorem crTIR_eval (nf : Bool) (W : L64Words) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (crTIR nf W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (absW x) (.cons (bits64 x) (.cons x ρ))) =
      ((crT nf W x).1, (crT nf W x).2, ()) := by
  unfold crT crTIR
  by_cases h1 : (absW x).toNat < 0x3e10000000000000
  · have h1' : (absW x).toNat < (0x3e10000000000000#64).toNat := h1
    simp only [Exp.evalP, Env.get, decide_eq_true_eq, h1, h1', ↓reduceIte, smallTIR_eval]
  · have h1' : ¬ (absW x).toNat < (0x3e10000000000000#64).toNat := h1
    simp only [Exp.evalP, Env.get, decide_eq_true_eq, h1, h1', ↓reduceIte, mainTIR_eval]

set_option maxRecDepth 20000 in
theorem log10p1InIR_eval (nf : Bool) (W : L64Words)
    {accP accN accS accSub accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accPF accNF accSF accSubF accTF : BitVec 64 → Binary64}
    (hP : AccIR64 accP accPF) (hN : AccIR64 accN accNF) (hS : AccIR64 accS accSF)
    (hSub : AccIR64 accSub accSubF) (hT : AccIR64 accT accTF) (x : Binary64) :
    (log10p1InIR nf W accP accN accS accSub accT).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) =
      ((log10p1InF nf W accPF accNF accSF accSubF accTF x).1,
        (log10p1InF nf W accPF accNF accSF accSubF accTF x).2, ()) := by
  unfold AccIR64 at hP hN hS hSub hT
  have hTl : l1pPowT.length = 64 := rfl
  have hKl : l1pPowK.length = 64 := rfl
  unfold log10p1InF lgpInZF nan2 inZ finW
  simp only [log10p1InIR, lgpZIR, nan2IR, finIR, Exp.evalP, Env.get, decide_eq_true_eq, Env.pushT,
    List.reverseAux, hP, hN, hS, hSub, hT, endsSIR_eval, hTl, hKl, l1pPowI, crTIR_eval,
    zStepIR_eval, bits64, absW, d64]
  generalize Sin.zStep (ExecFloat.Binary.ofNatBits wZ62) (crT nf W x).1 (crT nf W x).2 = z
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = ux
  generalize (BitVec.setWidth 32 (ux >>> 52)).toNat % 64 = i
  generalize l1pPowT.getD i 0 = t
  generalize l1pPowK.getD i 0 = k
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  split_ifs <;> rfl

/-- The function an instance names. -/
def log10p1InFn (nf : Bool) (W : L64Words)
    (accP accN accS accSub accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1DI :=
  ⟨name, log10p1InIR nf W accP accN accS accSub accT⟩

theorem log10p1InFn_run (nf : Bool) (W : L64Words)
    {accP accN accS accSub accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accPF accNF accSF accSubF accTF : BitVec 64 → Binary64}
    (hP : AccIR64 accP accPF) (hN : AccIR64 accN accNF) (hS : AccIR64 accS accSF)
    (hSub : AccIR64 accSub accSubF) (hT : AccIR64 accT accTF) (name : String) (x : Binary64) :
    (log10p1InFn nf W accP accN accS accSub accT name).run x =
      log10p1InF nf W accPF accNF accSF accSubF accTF x := by
  unfold log10p1InFn Fn1DI.run Exp.eval
  rw [log10p1InIR_eval nf W hP hN hS hSub hT x]

end Mathri.Log10p1
