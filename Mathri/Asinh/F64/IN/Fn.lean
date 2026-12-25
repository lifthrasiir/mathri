/-
The binary64 `asinh_in`, `acosh_in` and `atanh_in` as MathriIR programs, and their Lean models. On
the word `ux` of `x` and `ax = |ux|`:

    asinh:  ax ≥ 0x7ff0000000000000      → [x, x]                               (±∞, NaN)
            |x| < 2^-26                  → endsSF(x, bits(-x)): RN(asinh x) = x, asinh x - x has the
                                           sign of -x
            |x| < 2^1022                 → z = the fast path (`arInZ`, the sign of x put back) when
                                           finite, else the accurate path
            otherwise                    → z = the accurate path
            then                         → endsSF(z, bits(z)): [RZ, the next away from zero]
    acosh:  x = 1 → [+0, +0];  1 < x < 2^1022 → the fast path, else the accurate path;  x ≥ 2^1022
            → the accurate path;  +∞ → [+∞, +∞];  otherwise [NaN, NaN]
    atanh:  |x| < 2^-27 → endsSF(x, bits(x));  |x| < 2^-26 → the accurate path;  |x| < 1 → the fast
            path halved (`atInZ`), else the accurate path;  |x| = 1 → [±∞, ±∞];  otherwise
            [NaN, NaN]

The fast paths take `asinh_cr`'s arguments `(c, X)` (`asArgCR`, `acCRArg`, `atCRArg`) and `log X + c`
without Ziv's test, then the test and the step toward zero of `sin_in` (`Mathri.Tan.zStepIR`, the hot
C function `asinh_in_step` and the like). With `nf` (no FMA) the arguments run on Dekker's products,
`log X + c` is that of `asnZiv` and the step has its own width (`arInZN`, `atInZN`; the hot C
function `asinh_in_step_nf` and the like).
-/
module

public import Mathri.Asinh.F64.IN.NoFma.Fast
public import Mathri.Asinh.F64.CR.Fn
public import Mathri.Asinh.F64.CR.AcoshFn
public import Mathri.Asinh.F64.CR.AtanhFn
public import Mathri.Tan.F64.IN.FastIR
public import Mathri.F64.EndsSIR

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log Mathri.NoFma FloatLib.Floats
open Mathri.Tan (zStepIR zStepIR_eval)

/-! ## The Lean models -/

/-- A finite word: its magnitude below `∞`'s. -/
abbrev finW (z : Binary64) : Prop := (F64.bits64 z &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000

/-- The truncation `z` of `asinh x`, for `2^-26 ≤ |x|`. -/
def asInZF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wHuge.toNat then
    if finW (arInZN nf W (asArgCR nf (d64 (absW x).toNat)).2 (asArgCR nf (d64 (absW x).toNat)).1) then
      a64Sgn (arInZN nf W (asArgCR nf (d64 (absW x).toNat)).2 (asArgCR nf (d64 (absW x).toNat)).1) x
    else acc (F64.bits64 x)
  else acc (F64.bits64 x)

/-- `asinh_in`. -/
def asInF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x).toNat < 0x7ff0000000000000 then
    if (absW x).toNat < wTiny.toNat then endsSF x (F64.bits64 (-x))
    else endsSF (asInZF nf W acc x) (F64.bits64 (asInZF nf W acc x))
  else (x, x)

/-- The truncation `z` of `acosh x`, for `1 < x`. -/
def acInZF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (F64.bits64 x).toNat < wHuge.toNat then
    if finW (arInZN nf W (acCRArg nf x).2 (acCRArg nf x).1) then arInZN nf W (acCRArg nf x).2 (acCRArg nf x).1
    else acc (F64.bits64 x)
  else acc (F64.bits64 x)

/-- `[NaN, NaN]`. -/
def nan2 : Binary64 × Binary64 := (d64 0x7ff8000000000000, d64 0x7ff8000000000000)

/-- `acosh_in`. -/
def acInF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (F64.bits64 x).toNat < 0x7ff0000000000000 then
    if (F64.bits64 x).toNat < 0x3ff0000000000001 then
      if (F64.bits64 x).toNat < 0x3ff0000000000000 then nan2 else (d64 0, d64 0)
    else endsSF (acInZF nf W acc x) (F64.bits64 (acInZF nf W acc x))
  else if (F64.bits64 x).toNat < 0x7ff0000000000001 then (x, x) else nan2

/-- The truncation `z` of `atanh x`, for `2^-27 ≤ |x| < 1`. -/
def atInZF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wTiny.toNat then acc (F64.bits64 x)
  else if finW (atInZN nf W (atCRArg nf (d64 (absW x).toNat)).2 (atCRArg nf (d64 (absW x).toNat)).1) then
    a64Sgn (atInZN nf W (atCRArg nf (d64 (absW x).toNat)).2 (atCRArg nf (d64 (absW x).toNat)).1) x
  else acc (F64.bits64 x)

/-- `±∞` with the sign of `x`. -/
def infSgn (x : Binary64) : Binary64 :=
  d64 (0x7ff0000000000000#64 ^^^ (F64.bits64 x &&& 0x8000000000000000#64)).toNat

/-- `atanh_in`. -/
def atInF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × Binary64 :=
  if (absW x).toNat < 0x3ff0000000000000 then
    if (absW x).toNat < atCRwTiny.toNat then endsSF x (F64.bits64 x)
    else endsSF (atInZF nf W acc x) (F64.bits64 (atInZF nf W acc x))
  else if (absW x).toNat < 0x3ff0000000000001 then (infSgn x, infSgn x) else nan2

/-! ## The programs -/

/-- `log X + c` to the step toward zero, on `[X, c, …]`: the hot C function `name` on
`(rh·k, l'·k)`, with `k = ½` when `half`. -/
def arZIR (name : String) (half : Bool) (W : L64Words) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [A, X, c, …]
  .note (.rem "The result toward zero from y ~= log(X) + c (halved for atanh):\nh + l ~= log2(X) \
      from log2's kernel (a = 1024 is its exponent offset)") <|
  .let_ "A" (.f64 w1024)
  -- [X, A, X, c, …]
  (.let_ "X" (v# 1)
  -- [l, h, X, A, X, c, …]
  (.unpack (names := ["h", "l"]) (l64KerIR W)
  -- [rh, l, h, X, A, X, c, …]
  (.note (.rem "Times log 2 = LH + LL: y ~= rh + (l*LH + t + c), which the step function rounds \
      toward\nzero; it returns NaN where it cannot decide") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- [t, rh, l, h, X, A, X, c, …]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  (.call (ps := [.f64, .f64]) (params := ["h", "l"]) name .hot (zStepIR wInE62)
    (if half then
      .tcons (.mul64 (v# 1) (.f64 wHalfAt))
        (.tcons (.mul64 (.fma64 (v# 2) (.f64 wLnH) (.add64 (v# 0) (v# 7))) (.f64 wHalfAt)) .tnil)
    else .tcons (v# 1) (.tcons (.fma64 (v# 2) (.f64 wLnH) (.add64 (v# 0) (v# 7))) .tnil)))))))

/-- `log X + c` to the step toward zero without FMA, on `[X, c, …]`: the parts of `asnZivIR`, then
the hot C function `name` on `(rh·k, m·k)`, with `k = ½` when `half`. -/
def arnZIR (name : String) (half : Bool) (W : L64Words) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- [A, X, c, …]
  .note (.rem "The same without FMA. h + l ~= log2(X) from log2's kernel\n(a = 1024 is its \
      exponent offset)") <|
  .let_ "A" (.f64 w1024)
  -- [X, A, X, c, …]
  (.let_ "X" (v# 1)
  -- [l, h, X, A, X, c, …]
  (.unpack (names := ["h", "l"]) (l64dKerIR W)
  -- [h1, l, h, X, A, X, c, …]
  (.note (.rem "Times log 2 with a head and a tail: rh = h1*(head of log 2), h1 the high part of \
      h, is\nexact and d collects the other terms; the step function gets rh and d + c") <|
  .let_ "h1" (hiIR (v# 1) 27)
  -- [rh, h1, l, h, X, A, X, c, …]
  (.let_ "rh" (.mul64 (v# 0) (.f64 wLnHa))
  -- [d, rh, h1, l, h, X, A, X, c, …]
  (.let_ "d" (.add64 (.mul64 (v# 2) (.f64 wLnH))
      (.add64 (.mul64 (v# 3) (.f64 wLnHb)) (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 wLnHa))))
  (.call (ps := [.f64, .f64]) (params := ["h", "l"]) name .hot (zStepIR Mathri.Sinh.wE61)
    (if half then
      .tcons (.mul64 (v# 1) (.f64 wHalfAt)) (.tcons (.mul64 (.add64 (v# 0) (v# 8)) (.f64 wHalfAt)) .tnil)
    else .tcons (v# 1) (.tcons (.add64 (v# 0) (v# 8)) .tnil))))))))

/-- `log X + c` to the step toward zero, with FMA (`arZIR`, the hot C function `name`) or without
(`nf`: `arnZIR`, the hot C function `name_nf`). -/
def arZIRN (nf : Bool) (name : String) (half : Bool) (W : L64Words) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  if nf then arnZIR (name ++ "_nf") half W else arZIR name half W

/-- The finiteness test on `[z, …]`. -/
def finIR {Γ : List Ty} : Exp (.f64 :: Γ) .bool :=
  .ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64)

/-- `[NaN, NaN]`. -/
def nan2IR {Γ : List Ty} : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word 0x7ff8000000000000#64)) (.tcons (.ofBits64 (.word 0x7ff8000000000000#64)) .tnil)

/-- `asinh_in`'s `z`, on `[ax, ux, x]`. -/
def asZIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "z = asinh(x) toward zero: below 2^1022 the fast path, the accurate path where \
      it\ncannot decide (NaN) and above") <|
  .ite (.ult (v# 0) (.word wHuge))
    -- [a, ax, ux, x], then [X, c, a, ax, ux, x], then [z0, X, c, a, ax, ux, x]
    (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["c", "X"]) (asArgCRIR nf) (.let_ "z"
      (arZIRN nf "asinh_in_step" false W)
      (.ite finIR
        (.ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 5) (.word 0x8000000000000000#64))))
        (.let_ "ux" (v# 5) (acc _))))))
    (.let_ "ux" (v# 1) (acc _))

/-- `asinh_in`. -/
def asInIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "The interval [lo, hi] around asinh(x): asinh(x) rounded down and up") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word wTiny))
      (.note (.rem "|x| < 2^-26: asinh(x) is between x and the next binary64 toward zero") <|
      .let_ "x" (v# 2) (.let_ "umx" (.bits64 (.neg64 (v# 3))) endsSIR))
      (.note (.rem "Otherwise the ends are z and the next binary64 away from zero") <|
      .let_ "z" (asZIR nf W acc) (.let_ "uz" (.bits64 (v# 0)) endsSIR)))
    (.note (.rem "Infinities and NaN: both ends are x") <| .tcons (v# 2) (.tcons (v# 2) .tnil))))

/-- `acosh_in`'s `z`, on `[ux, x]`. -/
def acZIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .f64] .f64 :=
  .note (.rem "z = acosh(x) toward zero: below 2^1022 the fast path, the accurate path where \
      it\ncannot decide (NaN) and above") <|
  .ite (.ult (v# 0) (.word wHuge))
    -- [x, ux, x], then [X, c, x, ux, x], then [z0, X, c, x, ux, x]
    (.let_ "x" (v# 1) (.unpack (names := ["c", "X"]) (acCRArgIR nf) (.let_ "z"
      (arZIRN nf "acosh_in_step" false W)
      (.ite finIR (v# 0) (.let_ "ux" (v# 4) (acc _))))))
    (acc _)

/-- `acosh_in`. -/
def acInIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x]
  .note (.rem "The interval [lo, hi] around acosh(x): acosh(x) rounded down and up") <|
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "x < 1: NaN; x = 1: [+0, +0]") <| .ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.flag .invalid (v# 1) nan2IR)
        (.tcons (.f64 0) (.tcons (.f64 0) .tnil)))
      (.note (.rem "1 < x < +infinity: the ends are z and the next binary64 away from zero") <|
      .let_ "z" (acZIR nf W acc) (.let_ "uz" (.bits64 (v# 0)) endsSIR)))
    (.note (.rem "+infinity: both ends are x; NaN and negative x: NaN") <|
    .ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (.tcons (v# 1) (.tcons (v# 1) .tnil))
      (.flag .invalid (v# 1) nan2IR)))

/-- `atanh_in`'s `z`, on `[ax, ux, x]`. -/
def atZIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "z = atanh(x) toward zero: below 2^-26 the accurate path; else the fast path, and \
      the\naccurate path where it cannot decide (NaN)") <|
  .ite (.ult (v# 0) (.word wTiny))
    (.let_ "ux" (v# 1) (acc _))
    -- [a, ax, ux, x], then [X, c, a, ax, ux, x], then [z0, X, c, a, ax, ux, x]
    (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["c", "X"]) (atCRArgIR nf) (.let_ "z"
      (arZIRN nf "atanh_in_step" true W)
      (.ite finIR
        (.ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 5) (.word 0x8000000000000000#64))))
        (.let_ "ux" (v# 5) (acc _))))))

/-- `atanh_in`. -/
def atInIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "The interval [lo, hi] around atanh(x): atanh(x) rounded down and up") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.note (.rem "|x| < 2^-27: atanh(x) is between x and the next binary64 away from zero") <|
    .ite (.ult (v# 0) (.word atCRwTiny))
      (.let_ "x" (v# 2) (.let_ "ux" (v# 2) endsSIR))
      (.note (.rem "Otherwise the ends are z and the next binary64 away from zero") <|
      .let_ "z" (atZIR nf W acc) (.let_ "uz" (.bits64 (v# 0)) endsSIR)))
    (.note (.rem "|x| = 1: both ends are +-infinity; otherwise NaN") <|
    .ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.flag .divByZero (.f64 0)
        (.let_ "xinf" (.ofBits64 (.xor (.word 0x7ff0000000000000#64) (.and (v# 1)
          (.word 0x8000000000000000#64))))
          (.tcons (v# 0) (.tcons (v# 0) .tnil))))
      (.flag .invalid (v# 2) nan2IR))))

/-! ## The functions -/

/-- `asinh_in` as a function. -/
def asInFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI := ⟨name, asInIR nf W acc⟩

/-- `acosh_in` as a function. -/
def acInFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI := ⟨name, acInIR nf W acc⟩

/-- `atanh_in` as a function. -/
def atInFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI := ⟨name, atInIR nf W acc⟩

/-! ## The programs compute the models -/

set_option maxRecDepth 10000 in
private theorem arZIR_eval (name : String) (W : L64Words) {Γ : List Ty} (X c : Binary64)
    (ρ : Env Γ) :
    (arZIR name false W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X (.cons c ρ)) =
      arInZ W X c := by
  simp only [arZIR, Bool.false_eq_true, ↓reduceIte]
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerIR_eval]
  refine (zStepIR_eval _ _).trans ?_
  simp only [Env.get]
  unfold arInZ arInParts
  rfl

set_option maxRecDepth 10000 in
private theorem atZStepIR_eval (name : String) (W : L64Words) {Γ : List Ty} (X c : Binary64)
    (ρ : Env Γ) :
    (arZIR name true W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X (.cons c ρ)) =
      atInZ W X c := by
  simp only [arZIR, ↓reduceIte]
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerIR_eval]
  refine (zStepIR_eval _ _).trans ?_
  simp only [Env.get]
  unfold atInZ arInParts
  rfl

set_option maxRecDepth 10000 in
private theorem arnZIR_eval (name : String) (W : L64Words) {Γ : List Ty} (X c : Binary64)
    (ρ : Env Γ) :
    (arnZIR name false W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X (.cons c ρ)) =
      arnInZ W X c := by
  simp only [arnZIR, Bool.false_eq_true, ↓reduceIte]
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64dKerIR_eval, hiIR]
  refine (zStepIR_eval _ _).trans ?_
  simp only [Env.get]
  unfold arnInZ arnInParts lnHeadD hi hiWord
  rfl

set_option maxRecDepth 10000 in
private theorem atnZIR_eval (name : String) (W : L64Words) {Γ : List Ty} (X c : Binary64)
    (ρ : Env Γ) :
    (arnZIR name true W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X (.cons c ρ)) =
      atnInZ W X c := by
  simp only [arnZIR, ↓reduceIte]
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64dKerIR_eval, hiIR]
  refine (zStepIR_eval _ _).trans ?_
  simp only [Env.get]
  unfold atnInZ arnInParts lnHeadD hi hiWord
  rfl

private theorem arZIRN_eval (nf : Bool) (name : String) (W : L64Words) {Γ : List Ty}
    (X c : Binary64) (ρ : Env Γ) :
    (arZIRN nf name false W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X (.cons c ρ)) =
      arInZN nf W X c := by
  cases nf
  · simp only [arZIRN, arInZN, Bool.false_eq_true, ↓reduceIte]
    exact arZIR_eval name W X c ρ
  · simp only [arZIRN, arInZN, ↓reduceIte]
    exact arnZIR_eval _ W X c ρ

private theorem atZIRN_eval (nf : Bool) (name : String) (W : L64Words) {Γ : List Ty}
    (X c : Binary64) (ρ : Env Γ) :
    (arZIRN nf name true W).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons X (.cons c ρ)) =
      atInZN nf W X c := by
  cases nf
  · simp only [arZIRN, atInZN, Bool.false_eq_true, ↓reduceIte]
    exact atZStepIR_eval name W X c ρ
  · simp only [arZIRN, atInZN, ↓reduceIte]
    exact atnZIR_eval _ W X c ρ

set_option maxRecDepth 10000 in
theorem asInFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (asInFn nf W acc name).run x = asInF nf W accF x := by
  unfold AccIR64 at hacc
  unfold asInFn Fn1DI.run Exp.eval asInIR asInF asInZF finW a64Sgn wSgn64
  simp only [asZIR, finIR, Exp.evalP, Env.get, decide_eq_true_eq, asArgCRIR_eval, Env.pushT,
    List.reverseAux, arZIRN_eval, hacc, endsSIR_eval, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    bits64, d64, absW]
  split_ifs <;> rfl

set_option maxRecDepth 10000 in
theorem acInFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (acInFn nf W acc name).run x = acInF nf W accF x := by
  unfold AccIR64 at hacc
  unfold acInFn Fn1DI.run Exp.eval acInIR acInF acInZF finW nan2 nan2IR
  simp only [acZIR, finIR, Exp.evalP, Env.get, decide_eq_true_eq, acCRArgIR_eval, Env.pushT,
    List.reverseAux, arZIRN_eval, hacc, endsSIR_eval, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    bits64, d64]
  split_ifs <;> rfl

set_option maxRecDepth 10000 in
theorem atInFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (atInFn nf W acc name).run x = atInF nf W accF x := by
  unfold AccIR64 at hacc
  unfold atInFn Fn1DI.run Exp.eval atInIR atInF atInZF finW nan2 nan2IR infSgn a64Sgn wSgn64
  simp only [atZIR, finIR, Exp.evalP, Env.get, decide_eq_true_eq, atCRArgIR_eval, Env.pushT,
    List.reverseAux, atZIRN_eval, hacc, endsSIR_eval, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    bits64, d64, absW]
  split_ifs <;> rfl

end Mathri.Asinh
