/-
The binary64 `log2p1_in` (`mathri_log2p1_in`) as MathriIR programs, with FMA (`nf = false`) or
without (`nf = true`), and its Lean model. `cr`'s shell (`Mathri.Log2p1.lpShell64`) on each end,
around arms that give `(c, e)`, `c` a binary64 and `e` the sign word of `log2(1 + x) - c`, turned
into the ends `endsSF(c, e)` (`Mathri.F64.EndsS`). On the word `ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-60 (±0 too)              c = the small accurate path (`log2p1_accurate_small_in`), e = bits(c)
    ax < 2^-25                       h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))) as in `cr`;
                                     y = RN(h + l), d = (h - y) + l; |y|·2^-62 < |d| → (y, bits(d)),
                                     else the small accurate path
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                         log1pT x = (X, T); X without fraction bits and T = ±0
                                     → c = (cvt(bits(X) >> 52) + 1) - 1024 = log2(1 + x), e = 0;
                                     else `cr`'s main arm (h, l') with the test above, else the
                                     small accurate path below 2^-8, from there `log2p1_accurate_in`
                                     on the words of X and T
      +∞                             [+∞, +∞]
      +NaN                           [NaN, NaN]
    x = -1                           [-∞, -∞]        divide-by-zero
    otherwise (x < -1, -∞, -NaN)     [NaN, NaN]      invalid

The accurate paths truncate (`Mathri.Log2p1.lpAccSZ`, `lpAccMZ`): `c` is a strict truncation of
`log2(1 + x)`, `e = bits(c)`.
-/
module

public import Mathri.Log2p1.F64.CR.Fn
public import Mathri.Log2p1.F64.IN.LinM
public import Mathri.Log2p1.F64.IN.Exact
public import Mathri.Log2.F64.IN.Fn
public import Mathri.F64.EndsSIR

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean model -/

/-- The tiny arm, `|x| < 2^-60`. -/
def lpInTiny (C : List ℕ) (x : Binary64) : Binary64 × BitVec 64 :=
  withBits (accSZF C (bits64 x))

/-- The small arm, `2^-60 ≤ |x| < 2^-25`. -/
def lpInSmall (nf : Bool) (C : List ℕ) (x : Binary64) : Binary64 × BitVec 64 :=
  let h := x * d64 wKh
  let e := fmsN nf x (d64 wKh) h
  let l := e + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3))
  let y := h + l
  let d := h - y + l
  if Mathri.Exp2.absF y * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF d then (y, bits64 d)
  else withBits (accSZF C (bits64 x))

/-- The main arm, `|x| ≥ 2^-25`. -/
noncomputable def lpInMain (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) :
    Binary64 × BitVec 64 :=
  let X := (Mathri.Log1p.log1pT x).1
  let T := (Mathri.Log1p.log1pT x).2
  if (lpExactW x).toNat < (1#64).toNat then (l64Pow2 X (d64 w1024), 0#64)
  else
    let c := (if (absW x).toNat < 0x7fd0000000000000 then T else d64 wZero64) / X
    let r := l64KerN nf W X (d64 w1024)
    let l := r.2 + c * d64 wKh
    let y := r.1 + l
    let d := r.1 - y + l
    if Mathri.Exp2.absF y * d64 Mathri.Exp2.wE62 < Mathri.Exp2.absF d then (y, bits64 d)
    else withBits (if (absW x).toNat < 0x3f70000000000000 then accSZF D.C (bits64 x)
      else accMZF D (bits64 T) (bits64 X))

/-- From `2^-60` on. -/
noncomputable def lpInMn (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) :
    Binary64 × BitVec 64 :=
  if (absW x).toNat < 0x3e60000000000000 then lpInSmall nf D.C x else lpInMain nf W D x

/-- The ends of an arm. -/
def lpEnds (m : Binary64 → Binary64 × BitVec 64) (x : Binary64) : Binary64 × Binary64 :=
  endsSF (m x).1 (m x).2

/-- `log2p1_in`: `cr`'s shell on each end. -/
noncomputable def lpInF (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) :
    Binary64 × Binary64 :=
  (lpShell64 0x3c30000000000000 (fun x => (lpEnds (lpInTiny D.C) x).1)
      (fun x => (lpEnds (lpInMn nf W D) x).1) x,
    lpShell64 0x3c30000000000000 (fun x => (lpEnds (lpInTiny D.C) x).2)
      (fun x => (lpEnds (lpInMn nf W D) x).2) x)

/-! ## The program -/

/-- `|v|` by the word. -/
def absIR {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 v) (.word 0x7fffffffffffffff#64))

/-- The tiny arm, on `[ax, ux, x]`. -/
def lpInTinyIR (C : List ℕ) : Exp [.u64, .u64, .f64] (.tup [.f64, .u64]) :=
  .note (.rem "|x| < 2^-60: the truncating accurate path.") <|
  withBitsIR (.call (ps := [.u64]) (params := ["ux"]) "log2p1_accurate_small_in" .cold (accSZIR C [.u64])
    (.tcons (v# 1) .tnil))

/-- The small arm, on `[ax, ux, x]`. -/
def lpInSmallIR (nf : Bool) (C : List ℕ) : Exp [.u64, .u64, .f64] (.tup [.f64, .u64]) :=
  -- [h, ax, ux, x]
  .note (.rem "2^-60 <= |x| < 2^-25: h + l ~ log2(1 + x), as in _cr.") <|
  .let_ "h" (.mul64 (v# 2) (.f64 wKh))
  -- [e, h, ax, ux, x]
  (.let_ "e" (fmsNIR nf (v# 3) (.f64 wKh) (v# 0))
  -- [l, e, h, ax, ux, x]
  (.let_ "l" (.add64 (v# 0) (.mul64 (v# 4) (.add64 (.f64 wKl) (.mul64 (v# 4) (.add64 (.f64 wK2)
      (.mul64 (v# 4) (.f64 wK3)))))))
  -- [y, l, e, h, ax, ux, x]
  (.note (.rem "\ny + d = h + l: if |d| > |y| * 2^-62, the sign of d tells on which side of y") <|
   .note (.rem "the value lies; else take the accurate path.") <|
   .let_ "y" (.add64 (v# 2) (v# 0))
  -- [d, y, l, e, h, ax, ux, x]
  (.let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 1))
  (.ite (.lt64 (.mul64 (absIR (v# 1)) (.f64 Mathri.Exp2.wE62)) (absIR (v# 0)))
    (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
    (withBitsIR (.call (ps := [.u64]) (params := ["ux"]) "log2p1_accurate_small_in" .cold (accSZIR C [.u64])
      (.tcons (v# 6) .tnil))))))))

/-- The main arm, on `[ax, ux, x]`. -/
def lpInMainIR (nf : Bool) (W : L64Words) (D : L64AccData) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .u64]) :=
  -- [x, ax, ux, x], then [ax, x, ax, ux, x]
  .let_ "x" (v# 2) (.let_ "ax" (v# 1)
  -- [T, X, ax, x, ax, ux, x]
  (.note (.rem "1 + x = X + T exactly (X rounded, T the error).") <|
   .unpack (names := ["X", "T"]) Mathri.Log1p.log1pTIR
  (.note (.rem "If T = 0 and X is a power of two, log2(1 + x) = its exponent, exactly.") <|
   .ite (.ult (.or (.and (.bits64 (v# 1)) (.word wFrac64))
      (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) (.word 1#64))
    (.tcons (.sub64 (.add64 (.cvt64 (.shr (.bits64 (v# 1)) 52)) (.f64 wOne64)) (.f64 w1024))
      (.tcons (.word 0#64) .tnil))
  -- [c, T, X, …], [a, c, T, X, …], [X, a, c, T, X, …]
  (.note (.rem "\nElse c = T/X and (h, l) ~ log2(X) from the kernel of log2.") <|
   .let_ "c" (.div64 (.ite (.ult (v# 2) (.word 0x7fd0000000000000#64)) (v# 0) (.f64 wZero64)) (v# 1))
  (.let_ "a" (.f64 w1024) (.let_ "X" (v# 3)
  -- [l, h, X, a, c, T, X, ax, x, ax, ux, x]
  (.unpack (names := ["h", "l"]) (l64KerNIR nf W)
  -- [l', l, h, X, a, c, T, X, ax, x, ax, ux, x]
  (.let_ "lp" (.add64 (v# 0) (.mul64 (v# 4) (.f64 wKh)))
  -- [y, l', l, h, X, a, c, T, X, ax, x, ax, ux, x]
  (.note (.rem "\ny + d = h + l: if |d| > |y| * 2^-62, the sign of d decides.") <|
   .let_ "y" (.add64 (v# 2) (v# 0))
  -- [d, y, l', l, h, X, a, c, T, X, ax, x, ax, ux, x]
  (.let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 1))
  (.ite (.lt64 (.mul64 (absIR (v# 1)) (.f64 Mathri.Exp2.wE62)) (absIR (v# 0)))
    (.tcons (v# 1) (.tcons (.bits64 (v# 0)) .tnil))
    (.note (.rem "Undecided: the truncating accurate paths, the small one below 2^-8.") <|
     withBitsIR (.ite (.ult (v# 12) (.word 0x3f70000000000000#64))
      (.call (ps := [.u64]) (params := ["ux"]) "log2p1_accurate_small_in" .cold (accSZIR D.C [.u64])
        (.tcons (v# 13) .tnil))
      (.call (ps := [.u64, .u64]) (params := ["wT", "wX"]) "log2p1_accurate_in" .cold (accMZIR D [.u64, .u64])
        (.tcons (.bits64 (v# 8)) (.tcons (.bits64 (v# 9)) .tnil))))))))))))))))

/-- The arms from `2^-60` on, on `[ax, ux, x]`. -/
def lpInMnIR (nf : Bool) (W : L64Words) (D : L64AccData) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .u64]) :=
  .ite (.ult (v# 0) (.word 0x3e60000000000000#64)) (lpInSmallIR nf D.C) (lpInMainIR nf W D)

/-- Both ends `v`. -/
def twiceIR {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "v" v (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- `log2p1_in`. -/
def lpInIR (nf : Bool) (W : L64Words) (D : L64AccData) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "Each arm gives (c, e): c near log2(1 + x) and the sign word of the rest,") <|
  .note (.rem "from which the two ends are made.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3c30000000000000#64)) (.unpack (names := ["c", "e"]) (lpInTinyIR D.C) endsSIR)
    (.ite (.ult (v# 1) (.word 0xbff0000000000000#64))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64)) (.unpack (names := ["c", "e"]) (lpInMnIR nf W D) endsSIR)
        (.ite (.eq (v# 1) (.word 0x7ff0000000000000#64)) (twiceIR (v# 2))
          (.flag .invalid (v# 2) (twiceIR (.ofBits64 (.word 0x7ff8000000000000#64))))))
      (.ite (.eq (v# 1) (.word 0xbff0000000000000#64))
        (.flag .divByZero (.f64 0) (twiceIR (.ofBits64 (.word 0xfff0000000000000#64))))
        (.flag .invalid (v# 2) (twiceIR (.ofBits64 (.word 0x7ff8000000000000#64))))))))

/-- The function an instance names. -/
def lpInFn (nf : Bool) (W : L64Words) (D : L64AccData) (name : String) : Fn1DI :=
  ⟨name, lpInIR nf W D⟩

/-! ## The program computes the model -/

private theorem lpInTinyIR_eval (C : List ℕ) (x : Binary64) :
    (lpInTinyIR C).evalP pool0 (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((lpInTiny C x).1, (lpInTiny C x).2, ()) := by
  simp only [lpInTinyIR]
  rfl

private theorem lpInSmallIR_eval (nf : Bool) (C : List ℕ) (x : Binary64) :
    (lpInSmallIR nf C).evalP pool0 (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((lpInSmall nf C x).1, (lpInSmall nf C x).2, ()) := by
  simp only [lpInSmallIR, absIR, Exp.evalP, Env.get, fmsNIR_eval, decide_eq_true_eq,
    withBitsIR_eval]
  unfold lpInSmall Mathri.Exp2.absF
  simp only [d64, bits64]
  split_ifs <;> rfl

private theorem lpInMainIR_eval (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) :
    (lpInMainIR nf W D).evalP pool0 (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((lpInMain nf W D x).1, (lpInMain nf W D x).2, ()) := by
  simp only [lpInMainIR, absIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    Mathri.Log1p.log1pTIR_eval, l64KerNIR_eval, decide_eq_true_eq, withBitsIR_eval]
  unfold lpInMain lpExactW Mathri.Exp2.absF l64Pow2
  simp only [d64, bits64, absW, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  split_ifs <;> rfl

private theorem lpInMnIR_eval (nf : Bool) (W : L64Words) (D : L64AccData) (x : Binary64) :
    (lpInMnIR nf W D).evalP pool0 (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((lpInMn nf W D x).1, (lpInMn nf W D x).2, ()) := by
  simp only [lpInMnIR, Exp.evalP, Env.get, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reduceMod,
    Nat.reducePow]
  unfold lpInMn
  split_ifs
  · exact lpInSmallIR_eval nf D.C x
  · exact lpInMainIR_eval nf W D x

set_option maxRecDepth 20000 in
theorem lpInFn_run (nf : Bool) (W : L64Words) (D : L64AccData) (name : String) (x : Binary64) :
    (lpInFn nf W D name).run x = lpInF nf W D x := by
  unfold lpInFn Fn1DI.run Exp.eval
  have ht := lpInTinyIR_eval D.C x
  have hm := lpInMnIR_eval nf W D x
  simp only [lpInIR, twiceIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  simp only [absW, bits64] at ht hm
  rw [ht, hm]
  unfold lpInF lpShell64 lpEnds
  simp only [endsSIR_eval, absW, bits64, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  split_ifs <;> rfl

end Mathri.Log2p1
