/-
The binary64 `atan2` of every rounding mode without FMA, as MathriIR programs and their Lean models. With
`n <= d` the smaller and larger of `|y|`, `|x|`, the significands `nm`, `dm` in `[1, 2)` of the two give
`n/d = 2^-e (nm/dm)`, `nm/dm = q + ql` with Dekker's product. Where the exponents differ by `e <= 64`, the
kernel `Mathri.Atan.anfK` gives `arctan (n/d)` and `atan2` is `sgn y · (C ± T)`. Where they are farther
apart, `atan2` is next to `C`, or, for `x > 0` and `|y| < |x|`, it is `2^-e (q + ql)`: the ending runs on
`q + ql` and the result is scaled by `2^-e`. Normal operands only, and no rounded operation raises a flag
other than inexact on any input.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Kernel
public import Mathri.Atan2.F64.AnyMode.Fn
public import Mathri.F64.ModeEnds
public import Mathri.F64.ProdM

@[expose] public section

namespace Mathri.Atan2.F64.AnyMode

open Mathri.IR Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- The exponent bits of a word. -/
def nfExp (w : BitVec 64) : BitVec 64 := w &&& 0x7ff0000000000000#64

/-- The word of the significand of a word, as a binary64 in `[1, 2)`. -/
def nfSigW (w : BitVec 64) : BitVec 64 := (w &&& 0x000fffffffffffff#64) ||| 0x3ff0000000000000#64

/-- A binary64 cut to 26 bits, by its word. -/
def nfHi (x : Binary64) : Binary64 := d64 (bits64 x &&& 0xfffffffff8000000#64).toNat

/-- `(q, ql)`: the quotient `n/d` as a double-double, without FMA. -/
noncomputable def nfQ (m : Mode) (n d : Binary64) : Binary64 × Binary64 :=
  let ri := ExecFloat.Binary.div (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) d m
  let q := ExecFloat.Binary.mul n ri m
  let r := ExecFloat.Binary.sub (ExecFloat.Binary.sub
      (ExecFloat.Binary.sub n (ExecFloat.Binary.mul (nfHi q) (nfHi d) m) m)
      (ExecFloat.Binary.mul (nfHi q) (ExecFloat.Binary.sub d (nfHi d) m) m) m)
    (ExecFloat.Binary.mul (ExecFloat.Binary.sub q (nfHi q) m) d m) m
  (q, ExecFloat.Binary.mul r ri m)

/-- How far apart the exponents of the two words are, as a word `e·2^52`. -/
noncomputable def nfEw (y x : Binary64) : BitVec 64 := nfExp (aoWd y x) - nfExp (aoWn y x)

/-- Whether the exponents differ by more than `64`. -/
noncomputable def nfFar (y x : Binary64) : Bool := decide ((0x0400000000000000#64).toNat < (nfEw y x).toNat)

/-- The exponents taken off the significand of the smaller operand. -/
noncomputable def nfShift (y x : Binary64) : BitVec 64 := if nfFar y x = true then 0#64 else nfEw y x

/-- `(q, ql)` of the significands of the smaller and the larger operand, the smaller scaled by `2^-e`
for the near operands. -/
noncomputable def nfQQ (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  nfQ m (d64 (nfSigW (aoWn y x) - nfShift y x).toNat) (d64 (nfSigW (aoWd y x)).toNat)

/-- `(th, tl)` close to `arctan (n/d)` for the near operands, zeros for the far ones. -/
noncomputable def nfT (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  if nfFar y x = true then (d64 wZero64, d64 wZero64) else anfK m (nfQQ m y x).1 (nfQQ m y x).2

/-- `(s, l)` close to `|atan2(y, x)|` for the near operands. -/
noncomputable def nfK2 (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  aoComb m (aoSw y x) (aoNeg x) (nfT m y x).1 (nfT m y x).2

/-- Whether the angle is `C ± T` with `C` not `0`. -/
noncomputable def nfC (y x : Binary64) : Bool := aoSw y x || aoNeg x

/-- The magnitude's double-double: `(s, l)` near, `C` in two words or `q + ql` far. -/
noncomputable def nfMag (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  if nfFar y x = true then
    (if nfC y x = true then (aoCh (aoSw y x) (aoNeg x), aoCl (aoSw y x) (aoNeg x)) else nfQQ m y x)
  else nfK2 m y x

/-- Whether the result is `q + ql` scaled by `2^-e`. -/
noncomputable def nfFarX (y x : Binary64) : Bool := nfFar y x && !nfC y x

/-- Whether `2^-e` is too small for the result to stay normal. -/
noncomputable def nfDeep (y x : Binary64) : Bool := decide ((0x3fb0000000000000#64).toNat < (nfEw y x).toNat)

/-- The factor of the result. -/
noncomputable def nfSc (y x : Binary64) : Binary64 :=
  d64 (if nfFarX y x = true then
      (if nfDeep y x = true then 0x3ff0000000000000#64 else 0x3ff0000000000000#64 - nfEw y x)
    else 0x3ff0000000000000#64).toNat

/-- `1` where the program does not decide: an operand zero, subnormal, infinite or NaN, or a quotient too
small. -/
noncomputable def nfBad (y x : Binary64) : BitVec 64 :=
  if (aoWn y x).toNat < (0x0010000000000000#64).toNat then 1#64
  else if (aoWd y x).toNat < (0x7ff0000000000000#64).toNat then
    (if nfFarX y x = true then (if nfDeep y x = true then 1#64 else 0#64) else 0#64)
  else 1#64

/-- `(h, l)` close to `atan2(y, x)` (times `2^e` far with `x > 0`, `|y| < |x|`). -/
noncomputable def nfHL (m : Mode) (y x : Binary64) : Binary64 × Binary64 :=
  (a64Sgn (nfMag m y x).1 y, a64Sgn (nfMag m y x).2 y)

/-! The results next to zero: `x > 0` and `|y/x|` below `2^-1075`, where the result is below half the
least subnormal and rounds as `±2^-600·2^-600` does. -/

/-- Whether `x` is positive and finite, `y` not zero and `|y|·2^1077 < x` by the words. -/
noncomputable def nfTny (y x : Binary64) : Bool :=
  decide ((bits64 x).toNat < (0x7ff0000000000000#64).toNat) &&
    (decide ((0#64).toNat < (bits64 y &&& 0x7fffffffffffffff#64).toNat) &&
      decide (((bits64 y &&& 0x7fffffffffffffff#64) + 0x4350000000000000#64).toNat < (bits64 x).toNat))

/-- `2^-600`. -/
def wNfTny : Nat := 0x1a70000000000000

/-- `±2^-600` with the sign of `y`. -/
noncomputable def nfTnyA (y : Binary64) : Binary64 :=
  d64 (0x1a70000000000000#64 ||| (bits64 y &&& 0x8000000000000000#64)).toNat

/-- `±2^-1200` in the mode, with the sign of `y`. -/
noncomputable def nfTnyR (m : Mode) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.mul (nfTnyA y) (d64 wNfTny) m

/-- The function with the ending `e` of the double-double. -/
noncomputable def nfG (e : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (y x : Binary64) :
    Binary64 :=
  if nfTny y x = true then nfTnyR m y
  else if (nfBad y x).toNat < (1#64).toNat then
    ExecFloat.Binary.mul (e m (nfHL m y x).1 (nfHL m y x).2) (nfSc y x) m
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The faithful function, or NaN. -/
noncomputable def nfF : Mode → Binary64 → Binary64 → Binary64 := nfG fixDD

/-- The rounded function, or NaN. -/
noncomputable def nfCR : Mode → Binary64 → Binary64 → Binary64 :=
  nfG fun m => zivDDN m (ExecFloat.Binary.ofNatBits wAoE)

/-! ## The programs -/

/-- The kernel of `atan` as a value. -/
def nfKCall {Γ : List Ty} (qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["qh", "ql"]) "atan64_any_nf" .hot anfKIR
    (.tcons qh (.tcons ql .tnil))

theorem nfKCall_evalM {Γ : List Ty} (a b : Exp Γ .f64) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (nfKCall a b).evalM m pool ρ = ((anfK m (a.evalM m pool ρ) (b.evalM m pool ρ)).1,
      (anfK m (a.evalM m pool ρ) (b.evalM m pool ρ)).2, ()) :=
  anfKIR_evalM m pool _ _

/-- `(bad, sc, h, l)`, on `[x, y]`. -/
def nfHLIR : Exp [.f64, .f64] (.tup [.u64, .f64, .f64, .f64]) :=
  .note (.rem "In any rounding mode, without FMA: h + l ~ atan2(y, x)/sc for normal y, x; bad = 1 where\n\
      an operand is not normal, or x > 0 and |y/x| is below 2^-1019.") <|
    .let_ "wx" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
  (.let_ "sw" (.ult (v# 1) (v# 0))
  (.let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 3)))
  (.let_ "wn" (.ite (v# 1) (v# 3) (v# 2))
  (.let_ "wd" (.ite (v# 2) (v# 3) (v# 4))
    (.note (.rem "\nn <= d, e = ew/2^52 the difference of their exponents. Far (e > 64): C dominates, or\n\
        T = n/d.") <|
     .let_ "ew" (.isub (.and (v# 0) (.word 0x7ff0000000000000#64))
       (.and (v# 1) (.word 0x7ff0000000000000#64)))
  (.let_ "far" (.ult (.word 0x0400000000000000#64) (v# 0))
  (.note (.rem "nm, dm: the significands of n and d in [1, 2), nm over 2^e for the near operands.") <|
    .let_ "nw" (.isub (.or (.and (v# 3) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64))
      (.ite (v# 0) (.word 0#64) (v# 1)))
  (.let_ "dw" (.or (.and (v# 3) (.word 0x000fffffffffffff#64)) (.word 0x3ff0000000000000#64))
  (.let_ "nm" (.ofBits64 (v# 1))
  (.let_ "dm" (.ofBits64 (v# 1))
    (.note (.rem "nm/dm = q + ql, the remainder through halves of q and dm: no rounding that matters.") <|
     .let_ "ri" (.div64 (.f64 0x3ff0000000000000) (v# 0))
  (.let_ "q" (.mul64 (v# 2) (v# 0))
  (.let_ "qh" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0xfffffffff8000000#64)))
  (.let_ "dh" (.ofBits64 (.and (.bits64 (v# 3)) (.word 0xfffffffff8000000#64)))
  (.let_ "ql" (.mul64 (.sub64 (.sub64 (.sub64 (v# 5) (.mul64 (v# 1) (v# 0)))
      (.mul64 (v# 1) (.sub64 (v# 4) (v# 0)))) (.mul64 (.sub64 (v# 2) (v# 1)) (v# 4))) (v# 3))
  -- [ql, dh, qh, q, ri, dm, nm, dw, nw, far, ew, wd, wn, neg, sw, wy, wx, x, y]
  (.unpack (ts := [.f64, .f64]) (names := ["th", "tl"])
    (.ite (v# 9) (.tcons (.f64 wZero64) (.tcons (.f64 wZero64) .tnil))
      (nfKCall (v# 3) (v# 0)))
  (.let_ "sw1" (v# 16)
  (.let_ "neg1" (v# 16)
  (.let_ "th1" (v# 3)
  (.let_ "tl1" (v# 3)
  (.unpack (ts := [.f64, .f64]) (names := ["s", "lo"]) aoCombIR
  -- [lo, s, tl1, th1, neg1, sw1, tl, th, ql, dh, qh, q, ri, dm, nm, dw, nw, far, ew, wd, wn, neg, sw, …]
  (.let_ "c" (.ite (v# 22) (.bconst true) (v# 21))
  (.let_ "Ch" (.ite (v# 23) (.f64 wPI2h) (.ite (v# 22) (.f64 wPIh) (.f64 wZero64)))
  (.let_ "Cl" (.ite (v# 24) (.f64 wPI2l) (.ite (v# 23) (.f64 wPIl) (.f64 wZero64)))
  -- [Cl, Ch, c, lo, s, …]
  (.let_ "h0" (.ite (v# 20) (.ite (v# 2) (v# 1) (v# 14)) (v# 4))
  (.let_ "l0" (.ite (v# 21) (.ite (v# 3) (v# 1) (v# 12)) (v# 4))
  -- [l0, h0, Cl, Ch, c, lo, s, …]
  (.note (.rem "\nFar with x > 0 and |y| < |x|: the result is 2^-e times the ending on q + ql.") <|
    .let_ "farx" (.ite (v# 22) (.ite (v# 4) (.bconst false) (.bconst true)) (.bconst false))
  (.let_ "deep" (.ult (.word 0x3fb0000000000000#64) (v# 24))
  (.let_ "sc" (.ofBits64 (.ite (v# 1)
      (.ite (v# 0) (.word 0x3ff0000000000000#64) (.isub (.word 0x3ff0000000000000#64) (v# 25)))
      (.word 0x3ff0000000000000#64)))
  (.let_ "bad" (.ite (.ult (v# 28) (.word 0x0010000000000000#64)) (.word 1#64)
      (.ite (.ult (v# 27) (.word 0x7ff0000000000000#64))
        (.ite (v# 2) (.ite (v# 1) (.word 1#64) (.word 0#64)) (.word 0#64)) (.word 1#64)))
  -- [bad, sc, deep, farx, l0, h0, …, y at 35]
  (.note (.rem "The sign of y.") <|
    .tcons (v# 0) (.tcons (v# 1) (.tcons (aoSgnIR (v# 5) (.bits64 (v# 35)))
      (.tcons (aoSgnIR (v# 4) (.bits64 (v# 35))) .tnil)))))))))))))))))))))))))))))))))))

theorem nfHLIR_evalM (m : Mode) (pool : Nat → Binary32) (y x : Binary64) :
    nfHLIR.evalM m pool (.cons x (.cons y .nil)) =
      (nfBad y x, nfSc y x, (nfHL m y x).1, (nfHL m y x).2, ()) := by
  have sw : decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat <
      (bits64 y &&& 0x7fffffffffffffff#64).toNat) = aoSw y x := rfl
  have neg : decide ((0x7fffffffffffffff#64).toNat < (bits64 x).toNat) = aoNeg x := rfl
  have wn : (if aoSw y x = true then bits64 x &&& 0x7fffffffffffffff#64
      else bits64 y &&& 0x7fffffffffffffff#64) = aoWn y x := rfl
  have wd : (if aoSw y x = true then bits64 y &&& 0x7fffffffffffffff#64
      else bits64 x &&& 0x7fffffffffffffff#64) = aoWd y x := rfl
  have far : decide ((0x0400000000000000#64).toNat < (nfEw y x).toNat) = nfFar y x := rfl
  have deep : decide ((0x3fb0000000000000#64).toNat < (nfEw y x).toNat) = nfDeep y x := rfl
  have ew : (aoWd y x &&& 0x7ff0000000000000#64) - (aoWn y x &&& 0x7ff0000000000000#64) = nfEw y x :=
    rfl
  have c : ∀ a b : Bool, (if a = true then true else b) = (a || b) := by intro a b; cases a <;> rfl
  have nc : ∀ a b : Bool, (if a = true then (if b = true then false else true) else false) =
      (a && !b) := by intro a b; cases a <;> cases b <;> rfl
  simp only [bits64] at sw neg wn wd
  simp only [nfHLIR, Exp.evalM, Env.get, nfKCall_evalM, aoCombIR_evalM, aoSgnIR, Env.pushT, List.reverseAux]
  simp only [sw, neg, wn, wd, ew, far, deep, c, nc]
  have hC : (aoSw y x || aoNeg x) = nfC y x := rfl
  have hF : (nfFar y x && !nfC y x) = nfFarX y x := rfl
  simp only [hC, hF]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · unfold nfBad nfFarX nfDeep
    cases nfFar y x <;> cases nfC y x <;> simp only [decide_eq_true_eq]
  · unfold nfSc nfFarX nfDeep
    cases nfFar y x <;> cases nfC y x <;> simp only [decide_eq_true_eq]
  all_goals
    unfold nfHL nfMag
    unfold nfK2 nfT nfQQ nfQ nfShift nfHi nfSigW aoCh aoCl a64Sgn wSgn64 bits64
    cases nfFar y x <;> cases hc : nfC y x <;> rfl

/-- `(bad, sc, h, l)` by a call of `atan2_hl_any_nf`, then `body` on `[l, h, sc, bad, …]`. -/
def nfCall {Γ : List Ty} {t : Ty} (y x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: .f64 :: .u64 :: Γ) t) :
    Exp Γ t :=
  .unpack (ts := [.u64, .f64, .f64, .f64]) (names := ["bad", "sc", "h", "l"])
    (.call (ps := [.f64, .f64]) (params := ["y", "x"]) "atan2_hl_any_nf" .hot nfHLIR
      (.tcons y (.tcons x .tnil))) body

/-- `nfCall` for any program `K` in place of `nfHLIR`, so that it need not be unfolded. -/
private theorem nfCall_aux {Γ : List Ty} {t : Ty}
    (K : Exp [.f64, .f64] (.tup [.u64, .f64, .f64, .f64]))
    (y x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: .f64 :: .u64 :: Γ) t) (m : Mode)
    (pool : Nat → Binary32) (ρ : Env Γ) (b : BitVec 64) (sc h l : Binary64)
    (e : K.evalM m pool (.cons (x.evalM m pool ρ) (.cons (y.evalM m pool ρ) .nil)) =
      (b, sc, h, l, ())) :
    (Exp.unpack (ts := [.u64, .f64, .f64, .f64]) (names := ["bad", "sc", "h", "l"])
      (.call (ps := [.f64, .f64]) (params := ["y", "x"]) "atan2_hl_any_nf" .hot K
        (.tcons y (.tcons x .tnil))) body).evalM m pool ρ =
      body.evalM m pool (.cons l (.cons h (.cons sc (.cons b ρ)))) :=
  congrArg (fun p : BitVec 64 × Binary64 × Binary64 × Binary64 × Unit =>
      body.evalM m pool (.cons p.2.2.2.1 (.cons p.2.2.1 (.cons p.2.1 (.cons p.1 ρ))))) e

theorem nfCall_evalM {Γ : List Ty} {t : Ty} (y x : Exp Γ .f64)
    (body : Exp (.f64 :: .f64 :: .f64 :: .u64 :: Γ) t) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (nfCall y x body).evalM m pool ρ =
      body.evalM m pool (.cons (nfHL m (y.evalM m pool ρ) (x.evalM m pool ρ)).2
        (.cons (nfHL m (y.evalM m pool ρ) (x.evalM m pool ρ)).1
          (.cons (nfSc (y.evalM m pool ρ) (x.evalM m pool ρ))
            (.cons (nfBad (y.evalM m pool ρ) (x.evalM m pool ρ)) ρ)))) :=
  nfCall_aux nfHLIR y x body m pool ρ _ _ _ _ (nfHLIR_evalM m pool _ _)

/-- The context after the ending: `[r, l, h, sc, bad, x, y]`. -/
abbrev NfLast : List Ty := [.f64, .f64, .f64, .f64, .u64, .f64, .f64]

/-- `nfTny` on `NfLast`. -/
def nfTnyIR : Exp NfLast .bool :=
  .ite (.ult (.bits64 (v# 5)) (.word 0x7ff0000000000000#64))
    (.ite (.ult (.word 0#64) (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64)))
      (.ult (.iadd (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))
        (.word 0x4350000000000000#64)) (.bits64 (v# 5))) (.bconst false))
    (.bconst false)

/-- `r·sc` where `ok`, `nfTnyR` next to zero, else NaN; on `[r, l, h, sc, bad, x, y]`. -/
def nfLastIR (ok : Exp (.bool :: NfLast) .bool) : Exp NfLast .f64 :=
  .note (.rem "x > 0 and |y/x| below 2^-1075: the result is below half the least subnormal, and\n\
      rounds as +-2^-600 * 2^-600 does.") <|
  .let_ "tny" nfTnyIR
    (.ite (.expect (.ite (v# 0) (.bconst true) ok) true)
      (.mul64 (.ite (v# 0) (.ofBits64 (.or (.word 0x1a70000000000000#64)
            (.and (.bits64 (v# 7)) (.word 0x8000000000000000#64)))) (v# 1))
        (.ite (v# 0) (.f64 wNfTny) (v# 4)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

theorem nfTnyIR_evalM (m : Mode) (pool : Nat → Binary32) (r l h sc : Binary64) (bad : BitVec 64)
    (x y : Binary64) :
    nfTnyIR.evalM m pool (.cons r (.cons l (.cons h (.cons sc (.cons bad (.cons x (.cons y .nil))))))) =
      nfTny y x := by
  unfold nfTnyIR nfTny bits64
  simp only [Exp.evalM, Env.get]
  by_cases a : decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat <
      (0x7ff0000000000000#64).toNat) = true
  · by_cases b : decide ((0#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&&
        0x7fffffffffffffff#64).toNat) = true
    · simp only [a, b, ↓reduceIte, Bool.true_and]
    · simp only [a, b, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.false_and]
  · simp only [a, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

theorem nfLastIR_evalM (ok : Exp (.bool :: NfLast) .bool) (m : Mode) (pool : Nat → Binary32)
    (r l h sc : Binary64) (bad : BitVec 64) (x y : Binary64) (c : Bool)
    (hc : ok.evalM m pool (.cons (nfTny y x) (.cons r (.cons l (.cons h (.cons sc (.cons bad
      (.cons x (.cons y .nil)))))))) = c) :
    (nfLastIR ok).evalM m pool (.cons r (.cons l (.cons h (.cons sc (.cons bad (.cons x (.cons y
      .nil))))))) =
      if nfTny y x = true then nfTnyR m y
      else if c = true then ExecFloat.Binary.mul r sc m
      else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := by
  simp only [nfLastIR, Exp.evalM, Env.get, nfTnyIR_evalM, hc]
  unfold nfTnyR nfTnyA bits64
  cases nfTny y x
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]

/-- The program with the ending `e`, on `[x, y]`. -/
def nfIR (e : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "In the caller's rounding mode; NaN is undecided.") <|
  nfCall (v# 1) (v# 0)
    (.let_ "r" e (nfLastIR (.ult (v# 5) (.word 1#64))))

/-- The faithful program. -/
def nfFn : Fn2D := ⟨"mathri_atan2_p0_any_nf", nfIR fixDDIR⟩

theorem nfFn_runM (m : Mode) (y x : Binary64) : nfFn.runM m y x = nfF m y x := by
  unfold nfFn Fn2D.runM nfF nfG nfIR
  simp only [Exp.evalM, Env.get, nfCall_evalM, fixDDIR_evalM]
  rw [nfLastIR_evalM _ _ _ _ _ _ _ _ _ _ _ rfl]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]

/-- The rounded program. -/
def nfCRFn : Fn2D := ⟨"mathri_atan2_cr_any_nf", nfIR (zivDDNIR wAoE)⟩

theorem nfCRFn_runM (m : Mode) (y x : Binary64) : nfCRFn.runM m y x = nfCR m y x := by
  unfold nfCRFn Fn2D.runM nfCR nfG nfIR
  simp only [Exp.evalM, Env.get, nfCall_evalM, zivDDNIR_evalM]
  rw [nfLastIR_evalM _ _ _ _ _ _ _ _ _ _ _ rfl]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]

end Mathri.Atan2.F64.AnyMode
