/-
The correctly rounded binary64 `atanh` (`atanh_cr`) as a MathriIR program around its accurate path,
and its Lean model. On `a = |x|` (its word `ax`), the sign of `x` put back at the end:

    ax < 0x3e40000000000000 (a < 2^-27, ±0 too)  → x                RN(artanh x) = x (`atCR_tiny`)
    ax < 0x3e50000000000000 (a < 2^-26)          → the accurate path on x's word
    ax < 0x3ff0000000000000 (a < 1)              → Ziv's test on log q + RN(ql/q)   (`asZiv`)
        q + ql ≈ (1 + a)/(1 - a) (`Mathri.Asinh.atanhT`), log((1 + a)/(1 - a)) = 2·artanh a:
        the two ends the same binary64 → it times 0.5, with the sign of x; else the accurate path
    ax = 0x3ff0000000000000 (a = 1)              → ±∞
    otherwise (a > 1, ±∞, NaN)                   → NaN

Between `2^-27` and `2^-26`, `artanh x - x ≈ x³/3` reaches half an ulp of `x`, and `atanh_p0`'s
reduction is proved from `2^-26` on: the accurate path takes these inputs. The fast branch runs the
kernel of the binary64 `log2_cr` once. The program needs FMA.
-/
module

public import Mathri.Asinh.F64.CR.FastZiv
public import Mathri.Asinh.F64.CR.NoFma.Ziv
public import Mathri.Asinh.F64.CR.AtanhFastArg
public import Mathri.Asinh.F64.AtanhFn
public import Mathri.Asinh.F64.Fn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-- The word of `2^-27`: below it, `x`. -/
def atCRwTiny : BitVec 64 := 0x3e40000000000000#64

/-! ## The Lean model -/

/-- The fast path's answer when Ziv's test passes (halved), else the accurate path on `x`'s word. -/
def atCRSel (z : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if 0 < (F64.bits64 z.1 ^^^ F64.bits64 z.2).toNat then acc (F64.bits64 x)
  else Mathri.F64.a64Sgn (z.1 * d64 wHalfAt) x

/-- `atanh_cr`, around the accurate path `acc` on the word of `x`. -/
def atanhCRF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.F64.absW x).toNat < 0x3ff0000000000000 then
    if (Mathri.F64.absW x).toNat < atCRwTiny.toNat then x
    else if (Mathri.F64.absW x).toNat < wTiny.toNat then acc (F64.bits64 x)
    else atCRSel (asZivN nf W (atCRArg nf (F64.d64 (Mathri.F64.absW x).toNat)).2
        (atCRArg nf (F64.d64 (Mathri.F64.absW x).toNat)).1) acc x
  else if (Mathri.F64.absW x).toNat < 0x3ff0000000000001 then Mathri.F64.a64Sgn (d64 wInfAt) x
  else d64 Mathri.F64.wNaN64

/-! ## The program -/

/-- The arguments `(c, X)`, on `[a, …]`. -/
def atCRArgIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [q, ql, a, …]
  .note (.rem "Arguments (c, X) with 2*atanh(a) ~= log(X) + c: X = q and c = ql/q, where\nq + ql \
      ~= (1 + a)/(1 - a)") <|
  .unpack (names := ["ql", "q"]) (atanhTIR nf) (.tcons (.div64 (v# 1) (v# 0)) (.tcons (v# 0) .tnil))

/-- Ziv's test and the choice, on `[X, c, a, ax, ux, x]`. -/
def atCRSelIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  if nf then
  -- [ub, lb, X, c, a, ax, ux, x]
  .note (.rem "Ziv's test without FMA: if the ends lb and ub of the interval around log(X) + \
      c\nare the same binary64, that is the rounded value, else run the accurate path") <|
  .unpack (names := ["lb", "ub"]) (asnZivIR W)
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 6) (acc _))
    (.ofBits64 (.xor (.bits64 (.mul64 (v# 1) (.f64 wHalfAt)))
      (.and (v# 6) (.word 0x8000000000000000#64)))))
  else
  -- [A, X, c, a, ax, ux, x]
  .note (.rem "Ziv's test: h + l ~= log2(X) from log2's kernel (a = 1024 is its exponent offset)") <|
  .let_ "A" (.f64 w1024)
  -- [X, A, X, c, …]
  (.let_ "X" (v# 1)
  -- [l, h, X, A, X, c, …]
  (.unpack (names := ["h", "l"]) (l64KerIR W)
  -- [rh, l, h, X, A, X, c, …]
  (.note (.rem "Times log 2 = LH + LL, then c: rh + m ~= log(X) + c, and e = rh*2^-63 bounds the \
      error") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- [t, rh, l, h, X, A, X, c, …]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  -- [m, t, rh, l, h, X, A, X, c, …]
  (.let_ "m" (.add64 (v# 0) (v# 7))
  -- [e, m, t, rh, l, h, X, A, X, c, …]
  (.let_ "e" (.mul64 (v# 2) (.f64 wE63))
  -- [lb, e, m, t, rh, l, h, X, A, X, c, …]
  (.note (.rem "The two ends of the interval; if they differ, run the accurate path on x") <|
  .let_ "lb" (.add64 (v# 3) (.fma64 (v# 4) (.f64 wLnH) (.sub64 (v# 1) (v# 0))))
  -- [ub, lb, e, m, t, rh, l, h, X, A, X, c, a, ax, ux, x]
  (.let_ "ub" (.add64 (v# 4) (.fma64 (v# 5) (.f64 wLnH) (.add64 (v# 2) (v# 1))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 14) (acc _))
    (.ofBits64 (.xor (.bits64 (.mul64 (v# 1) (.f64 wHalfAt)))
      (.and (v# 14) (.word 0x8000000000000000#64)))))))))))))

/-- `atanh_cr`. -/
def atanhCRIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "Correctly rounded atanh(x) from a = |x|: a fast estimate with a rounding test, and \
      an\naccurate path; the sign of x is put back at the end") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.note (.rem "|x| < 2^-27: atanh(x) rounds to x.\nUp to 2^-26 x^3/3 may reach half an ulp: \
        accurate path") <|
    .ite (.ult (v# 0) (.word atCRwTiny)) (.flag .underflow (v# 2) (v# 2))
      (.ite (.ult (v# 0) (.word wTiny))
        (.let_ "ux" (v# 1) (acc _))
        -- [a, ax, ux, x], then [X, c, a, ax, ux, x]
        (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["c", "X"]) (atCRArgIR nf)
          (atCRSelIR nf W acc)))))
    (.note (.rem "|x| = 1: +-infinity; |x| > 1, infinities and NaN: NaN") <|
    .ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.xor (.word 0x7ff0000000000000#64) (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-! ## The program computes the model -/

theorem atCRArgIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (atCRArgIR nf).evalP pool (.cons a ρ) = ((atCRArg nf a).1, (atCRArg nf a).2, ()) := by
  simp only [atCRArgIR, atCRArg, Exp.evalP, Env.get, atanhTIR_eval, Env.pushT, List.reverseAux]

private theorem atanhCRIR_eval (nf : Bool) (W : L64Words)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (x : Binary64) :
    (atanhCRIR nf W acc).eval (.cons x .nil) = atanhCRF nf W accF x := by
  unfold AccIR64 at hacc
  cases nf
  · unfold Exp.eval atanhCRIR atanhCRF atCRSel asZivN asZiv
    simp only [atCRSelIR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq,
      atCRArgIR_eval, Env.pushT, List.reverseAux, l64KerIR_eval, lnHead, hacc]
    rfl
  · unfold Exp.eval atanhCRIR atanhCRF atCRSel asZivN
    simp only [atCRSelIR, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq, atCRArgIR_eval,
      Env.pushT, List.reverseAux, asnZivIR_eval, hacc]
    rfl

/-- The function an instance names. -/
def atanhCRFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1D :=
  ⟨name, atanhCRIR nf W acc⟩

theorem atanhCRFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (atanhCRFn nf W acc name).run x = atanhCRF nf W accF x := atanhCRIR_eval nf W hacc x

end Mathri.Asinh
