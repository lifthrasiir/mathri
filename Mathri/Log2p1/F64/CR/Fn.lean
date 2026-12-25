/-
The binary64 `log2p1_cr` programs as MathriIR programs, with FMA (`nf = false`) or without
(`nf = true`). On the word `ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-60                          the small accurate path (`accSIR`), underflow flag
    ax < 2^-25                          h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))),
                                        e = x·K - h exactly; Ziv's test, else `accSIR`
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                            log1pT x = (X, T), c = RN(T/X) (0 from 2^1022),
                                        (h, l) = log2's kernel on X, l' = RN(l + RN(c·K));
                                        Ziv's test on (h, l'), else below 2^-8 `accSIR`,
                                        from there `accMIR` on the words of X, T
      +∞                                x
      +NaN                              NaN
    x = -1                              -∞                      divide-by-zero
    otherwise (x < -1, -∞, -NaN)        NaN                     invalid

Ziv's test: `RN(h + RN(l ∓ RN(h·2^-62)))` with the same word (`Mathri.Log2p1.lp_ziv`). `K3 = RN(1/(3 log 2))`.
-/
module

public import Mathri.Log2p1.F64.P0.Fn
public import Mathri.Log2.F64.NoFma.Kernel
public import Mathri.Log2p1.F64.CR.LinAccM
public import Mathri.Log2p1.F64.CR.LinAccS
public import Mathri.Log2p1.F64.CR.Ziv

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- `K3 = RN(1/(3 log 2)) = 0x1.ec709dc3a03fdp-2`. -/
def wK3 : Nat := 0x3fdec709dc3a03fd

/-! ## The Lean model -/

/-- The small accurate path on a word, as its cold call computes it. -/
def accSF (C : List ℕ) (w : BitVec 64) : Binary64 :=
  (accSIR C [.u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

/-- The main accurate path on the words of `T` and `X`, as its cold call computes it. -/
def accMF (D : L64AccData) (wT wX : BitVec 64) : Binary64 :=
  (accMIR D [.u64, .u64]).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons wX (.cons wT .nil))

/-- The small arm, `2^-60 ≤ |x| < 2^-25`. -/
def lpCRSmall (nf : Bool) (C : List ℕ) (x : Binary64) : Binary64 :=
  let h := x * d64 wKh
  let e := fmsN nf x (d64 wKh) h
  let l := e + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3))
  let lb := h + (l - h * d64 wE62)
  let ub := h + (l + h * d64 wE62)
  if 0 < (bits64 lb ^^^ bits64 ub).toNat then accSF C (bits64 x) else lb

/-- The main arm, `|x| ≥ 2^-25`. -/
noncomputable def lpCRMain (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) :
    Binary64 :=
  let X := (Mathri.Log1p.log1pT x).1
  let T := (Mathri.Log1p.log1pT x).2
  let c := (if (absW x).toNat < 0x7fd0000000000000 then T else d64 wZero64) / X
  let r := l64KerN nf W X (d64 w1024)
  let l := r.2 + c * d64 wKh
  let lb := r.1 + (l - r.1 * d64 wE62)
  let ub := r.1 + (l + r.1 * d64 wE62)
  if 0 < (bits64 lb ^^^ bits64 ub).toNat then
    (if (absW x).toNat < 0x3f70000000000000 then accSF D.C (bits64 x)
      else accMF D (bits64 T) (bits64 X))
  else lb

/-- From `2^-60` on. -/
noncomputable def lpCRMn (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x3e60000000000000 then lpCRSmall nf D.C x else lpCRMain nf W D x

/-- `log2p1_cr`. -/
noncomputable def lpCRF (nf : Bool) (W : L64Words) (D : L64AccData) : Binary64 → Binary64 :=
  lpShell64 0x3c30000000000000 (fun x => accSF D.C (bits64 x)) (lpCRMn nf W D)

/-! ## The program -/

/-- The small accurate path as the cold C function `log2p1_accurate_small`, on `[ax, ux, x]`. -/
def lpAccSCall (C : List ℕ) : Exp [.u64, .u64, .f64] .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "log2p1_accurate_small" .cold (accSIR C [.u64]) (.tcons (v# 1) .tnil)

/-- The tiny arm, `|x| < 2^-60`, on `[ax, ux, x]`. -/
def lpCRTinyIR (C : List ℕ) : Exp [.u64, .u64, .f64] .f64 :=
  .note (.rem "|x| < 2^-60: the integer accurate path decides; raise underflow.") <|
  .let_ "r" (lpAccSCall C) (.flag .underflow (v# 0) (v# 0))

/-- The small arm, `2^-60 ≤ |x| < 2^-25`, on `[ax, ux, x]`. -/
def lpCRSmallIR (nf : Bool) (C : List ℕ) : Exp [.u64, .u64, .f64] .f64 :=
  -- [h, ax, ux, x]
  .note (.rem "2^-60 <= |x| < 2^-25: h + l ~ log2(1 + x) = x*K + x^2*K2 + x^3*K3,") <|
  .note (.rem "with K + Kl ~ 1/log 2; e is the error of the product x*K.") <|
  .let_ "h" (.mul64 (v# 2) (.f64 wKh))
  -- [e, h, ax, ux, x]
  (.let_ "e" (fmsNIR nf (v# 3) (.f64 wKh) (v# 0))
  -- [t, e, h, ax, ux, x]
  (.let_ "t" (.mul64 (v# 4) (.add64 (.f64 wKl) (.mul64 (v# 4) (.add64 (.f64 wK2)
      (.mul64 (v# 4) (.f64 wK3))))))
  -- [l, t, e, h, ax, ux, x]
  (.let_ "l" (.add64 (v# 1) (v# 0))
  -- [err, l, t, e, h, ax, ux, x]
  (.note (.rem "\nZiv's test: if h + (l - err) and h + (l + err) round differently,") <|
   .note (.rem "take the accurate path.") <|
   .let_ "err" (.mul64 (v# 3) (.f64 wE62))
  -- [lb, err, l, t, e, h, ax, ux, x]
  (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, err, l, t, e, h, ax, ux, x]
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.call (ps := [.u64]) (params := ["ux"]) "log2p1_accurate_small" .cold (accSIR C [.u64]) (.tcons (v# 8) .tnil))
    (v# 1))))))))

/-- The main arm, `|x| ≥ 2^-25`, on `[ax, ux, x]`. -/
def lpCRMainIR (nf : Bool) (W : L64Words) (D : L64AccData) : Exp [.u64, .u64, .f64] .f64 :=
  -- [x, ax, ux, x], then [ax, x, ax, ux, x]
  .let_ "x" (v# 2) (.let_ "ax" (v# 1)
  -- [T, X, ax, x, ax, ux, x]
  (.note (.rem "1 + x = X + T exactly (X rounded, T the error).") <|
   .unpack (names := ["X", "T"]) Mathri.Log1p.log1pTIR
  -- [c, T, X, …], [a, c, T, X, …], [X, a, c, T, X, …]
  (.note (.rem "c = T/X (0 from |x| >= 2^1022, where T/X would underflow).") <|
   .let_ "c" (.div64 (.ite (.ult (v# 2) (.word 0x7fd0000000000000#64)) (v# 0) (.f64 wZero64)) (v# 1))
  (.let_ "a" (.f64 w1024) (.let_ "X" (v# 3)
  -- [l, h, X, a, c, T, X, ax, x, ax, ux, x]
  (.note (.rem "\n(h, l) ~ log2(X), from the kernel of log2.") <|
   .unpack (names := ["h", "l"]) (l64KerNIR nf W)
  -- [l', l, h, X, a, c, T, …]
  (.note (.rem "log2(1 + x) = log2(X) + log2(1 + c), the latter about c/log 2.") <|
   .let_ "lp" (.add64 (v# 0) (.mul64 (v# 4) (.f64 wKh)))
  -- [err, l', l, h, X, a, c, T, …]
  (.note (.rem "\nZiv's test on h + l' with error bound h * 2^-62.") <|
   .let_ "err" (.mul64 (v# 2) (.f64 wE62))
  -- [lb, err, l', l, h, X, a, c, T, …]
  (.let_ "lb" (.add64 (v# 3) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, err, l', l, h, X, a, c, T, X, …]
  (.let_ "ub" (.add64 (v# 4) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.note (.rem "Undecided: small accurate path below 2^-8, else the main one.") <|
     .ite (.ult (v# 11) (.word 0x3f70000000000000#64))
      (.call (ps := [.u64]) (params := ["ux"]) "log2p1_accurate_small" .cold (accSIR D.C [.u64]) (.tcons (v# 14) .tnil))
      (.call (ps := [.u64, .u64]) (params := ["wT", "wX"]) "log2p1_accurate" .cold (accMIR D [.u64, .u64])
        (.tcons (.bits64 (v# 9)) (.tcons (.bits64 (v# 6)) .tnil))))
    (v# 1))))))))))))

/-- The arms from `2^-60` on, on `[ax, ux, x]`. -/
def lpCRMnIR (nf : Bool) (W : L64Words) (D : L64AccData) : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 0) (.word 0x3e60000000000000#64)) (lpCRSmallIR nf D.C) (lpCRMainIR nf W D)

/-- `log2p1_cr`. -/
def lpCRIR (nf : Bool) (W : L64Words) (D : L64AccData) : Exp [.f64] .f64 :=
  lpShell64IR 0x3c30000000000000#64 (lpCRTinyIR D.C) (lpCRMnIR nf W D)

/-- The function an instance names. -/
def lpCRFn (nf : Bool) (W : L64Words) (D : L64AccData) (name : String) : Fn1D := ⟨name, lpCRIR nf W D⟩

/-! ## The program computes the model -/

/-- The pool `Exp.eval` reads constants from. -/
abbrev pool0 : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

private theorem lpCRTinyIR_eval (C : List ℕ) (x : Binary64) :
    (lpCRTinyIR C).evalP pool0 (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      accSF C (bits64 x) := by
  simp only [lpCRTinyIR, lpAccSCall, Exp.evalP, Env.get]
  rfl

private theorem lpCRSmallIR_eval (nf : Bool) (C : List ℕ) (x : Binary64) :
    (lpCRSmallIR nf C).evalP pool0 (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      lpCRSmall nf C x := by
  simp only [lpCRSmallIR, Exp.evalP, Env.get, fmsNIR_eval, decide_eq_true_eq]
  rfl

private theorem lpCRMainIR_eval (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) :
    (lpCRMainIR nf W D).evalP pool0 (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      lpCRMain nf W D x := by
  simp only [lpCRMainIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    Mathri.Log1p.log1pTIR_eval, l64KerNIR_eval, decide_eq_true_eq]
  rfl

private theorem lpCRMnIR_eval (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) :
    (lpCRMnIR nf W D).evalP pool0 (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      lpCRMn nf W D x := by
  simp only [lpCRMnIR, Exp.evalP, Env.get, decide_eq_true_eq, lpCRSmallIR_eval, lpCRMainIR_eval]
  rfl

theorem lpCRFn_run (nf : Bool) (W : L64Words) (D : L64AccData) (name : String) (x : Binary64) :
    (lpCRFn nf W D name).run x = lpCRF nf W D x := by
  show (lpShell64IR _ _ _).eval (.cons x .nil) = _
  unfold Exp.eval lpShell64IR lpCRF lpShell64
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rw [lpCRTinyIR_eval, lpCRMnIR_eval]
  rfl

end Mathri.Log2p1
