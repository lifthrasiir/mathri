/-
The binary64 `compoundn`: the Lean models and the programs of its core (`cnMagWord`, `cnMagIR`) on
`x` and the word `n`, and of its shell (`compoundnG`, `compoundnIR`).

The core is `pown`'s (`Mathri.Pow.pnMagWord`) on `hn + ln ≈ L = log2(1 + x)` in place of `log2|x|`,
a pair with `|ln| ≤ 2^-53·|hn + ln|` (`cnHL`), from two arms on `ax = |x|`:

    ax < 2^-450         1                       ((1 + x)^n is within 2^-385 of 1)
    ax < 2^-25          h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))), e = x·K - h exactly:
                        `log2p1_cr`'s small arm (`Mathri.Log2p1.lpCRSmall`)
    otherwise           (X, T) with X + T = 1 + x (`Mathri.Log1p.log1pT`), c = RN(T/X) (0 from
                        2^1022), (h, l) = pown's renormalized `log2_cr` kernel on X
                        (`Mathri.Pow.pdHn`, `pdLn`), l = RN(l + RN(c·K))

and `hn = RN(h + l)`, `ln = (h - hn) + l` (exact). With `n = nh + nl` (`Mathri.Pow.pnNl`):

    th0 = nh·hn,  c = nl·hn,  th = th0 + c
    tl  = (pdTP(nh, hn, th0) + nh·ln) + ((th0 - th) + c)

then `pown`'s power of two `2^(th + tl)` (`Mathri.Pow.pdScale`) and its tests on `th`.

The shell (`compoundnG`), F.10.4.2, as `compoundnf`'s (`Mathri.Compoundn.cmfG`):

    -1 < x < +∞:  x = ±0 or n = 0 → 1, otherwise the core
    n = 0         → NaN for x < -1 (-∞ too), raising invalid; 1 otherwise (a NaN too)
    x = -1        → +∞ for n < 0, raising divide-by-zero; +0 for n > 0
    x = +∞        → +0 for n < 0, +∞ for n > 0
    otherwise     → NaN (x < -1, -∞, a NaN), raising invalid but for a NaN
-/
module

public import Mathri.Pow.F64.FnN
public import Mathri.Log1p.F64.OnePlus
public import Mathri.Log2p1.F64.CR.Fn
public import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Compoundn

variable {nf : Bool}

open Mathri.Pow
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2p1 (wKh wKl wK2 wK3)
open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval L64Words wMinN w1076 w1024 w2p52)
open Mathri.Exp2 (E64Words wM64)

/-- `2^-450`: below, `(1 + x)^n` is `1` within an ulp. -/
def wTiny : Nat := 0x23d0000000000000

/-- `2^-25`: the small arm below. -/
def wSmall : Nat := 0x3e60000000000000

/-! ## The models -/

/-- The small arm's `(h, l)`, `|x| < 2^-25`. -/
def cnSm (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  let h := x * d64 wKh
  (h, fmsN nf x (d64 wKh) h + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3)))

/-- `c = RN(T/X)`, `0` from `2^1022`. -/
noncomputable def cnC (x : Binary64) : Binary64 :=
  (if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2 else d64 wZero64) /
    (Mathri.Log1p.log1pT x).1

/-- The main arm's `(h, l)`, `|x| ≥ 2^-25`: `pown`'s pair on `X`, `l` with `RN(c·K)` added. -/
noncomputable def cnMn (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let ax := word64 (Mathri.Log1p.log1pT x).1
  (pdHn nf L ax, pdLn nf L ax + cnC x * d64 wKh)

/-- `(h, l)` from the arm of `x`. -/
noncomputable def cnHL0 (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < wSmall then cnSm nf x else cnMn nf L x

/-- `(hn, ln)`: `(h, l)` renormalized. -/
noncomputable def cnHL (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  let h := (cnHL0 nf L x).1
  let l := (cnHL0 nf L x).2
  (h + l, (h - (h + l)) + l)

/-- `th = nh·hn + nl·hn`. -/
noncomputable def cnTh (nf : Bool) (L : L64Words) (x nh nl : Binary64) : Binary64 :=
  nh * (cnHL nf L x).1 + nl * (cnHL nf L x).1

/-- `tl = (pdTP(nh, hn, th0) + nh·ln) + ((th0 - th) + c)`. -/
noncomputable def cnTl (nf : Bool) (L : L64Words) (x nh nl : Binary64) : Binary64 :=
  (pdTP nf nh (cnHL nf L x).1 (nh * (cnHL nf L x).1) + nh * (cnHL nf L x).2) +
    ((nh * (cnHL nf L x).1 - cnTh nf L x nh nl) + nl * (cnHL nf L x).1)

/-- **The core of `compoundn`** on `|x| ≥ 2^-450`: `(1 + x)^(nh + nl)`. -/
noncomputable def cnMag (nf : Bool) (L : L64Words) (E : E64Words) (x nh nl : Binary64) : Binary64 :=
  if decide (cnTh nf L x nh nl < d64 w1024q) then
    (if decide (d64 wM1075 < cnTh nf L x nh nl) then pdScale nf E (cnTh nf L x nh nl) (cnTl nf L x nh nl)
      else ofW64 0#64)
  else ofW64 0x7ff0000000000000#64

/-- `cnHL` step by step as its program (`cnHLIR`). -/
noncomputable def cnHLWord (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 × Binary64 :=
  if decide ((absW x).toNat < (BitVec.ofNat 64 wSmall).toNat) then
    let h := x * d64 wKh
    let l := fmsN nf x (d64 wKh) h + x * (d64 wKl + x * (d64 wK2 + x * d64 wK3))
    let hn := h + l
    (hn, (h - hn) + l)
  else
    let X := (Mathri.Log1p.log1pT x).1
    let T := (Mathri.Log1p.log1pT x).2
    let c := (if decide ((absW x).toNat < (0x7fd0000000000000#64).toNat) then T else d64 wZero64) / X
    let wX := word64 X
    let a := if decide (wX.toNat < wMinN.toNat) then d64 w1076 else d64 w1024
    let x' := if decide (wX.toNat < wMinN.toNat) then ofW64 wX * d64 w2p52 else ofW64 wX
    let r := l64KerN nf L x' a
    let hn0 := r.1 + r.2
    let ln0 := (r.1 - hn0) + r.2
    let l := ln0 + c * d64 wKh
    let hn := hn0 + l
    (hn, (hn0 - hn) + l)

/-- `cnMag` on words, step by step as its program (`cnMagIR`). -/
noncomputable def cnMagWord (nf : Bool) (L : L64Words) (E : E64Words) (x : Binary64) (n : BitVec 64) :
    BitVec 64 :=
  if decide ((absW x).toNat < (BitVec.ofNat 64 wTiny).toNat) then 0x3ff0000000000000#64
  else
    let hn := (cnHLWord nf L x).1
    let ln := (cnHLWord nf L x).2
    let nh := cvt64F n
    let nl := pnNl n
    let th0 := nh * hn
    let c := nl * hn
    let th := th0 + c
    let tl := (pdTP nf nh hn th0 + nh * ln) + ((th0 - th) + c)
    if decide (th < d64 w1024q) then
      (if decide (d64 wM1075 < th) then
        let k := pdEK nf E th
        let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
        let W := word64 (k.1 + fl') + ((k.2.2 >>> 12) <<< 52)
        if decide (th < d64 wM1020) then word64 (ofW64 (W + 0x0400000000000000#64) * d64 wM64)
        else if decide (th < d64 w1022) then W
        else word64 (ofW64 (W + 0xfff0000000000000#64) * d64 wTwo64)
      else 0#64)
    else 0x7ff0000000000000#64

/-- **The core's word**: `(1 + x)^n`, below `2^63`. -/
noncomputable def cnMagW (nf : Bool) (L : L64Words) (E : E64Words) (x : Binary64) (n : BitVec 64) :
    BitVec 64 :=
  cnMagWord nf L E x n &&& 0x7fffffffffffffff#64

/-- `compoundn(x, n)` around the core `mag x n`. -/
def compoundnG (mag : Binary64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : Binary64 :=
  let ux := word64 x
  let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
  if decide (ux.toNat < (0x7ff0000000000000#64 + ((ux >>> 63) <<< 62)).toNat) then
    (if decide (ux &&& 0x7fffffffffffffff#64 = 0#64) then ofW64 0x3ff0000000000000#64
    else if decide (n = 0#64) then ofW64 0x3ff0000000000000#64
    else ofW64 (mag x n))
  else if decide (n = 0#64) then
    (if decide ((ux - 0xbff0000000000001#64).toNat < (0x4000000000000000#64).toNat) then
      ofW64 0x7ff8000000000000#64
    else ofW64 0x3ff0000000000000#64)
  else if decide (ux = 0xbff0000000000000#64) then
    (if nneg then ofW64 0x7ff0000000000000#64 else ofW64 0#64)
  else if decide (ux = 0x7ff0000000000000#64) then
    (if nneg then ofW64 0#64 else ofW64 0x7ff0000000000000#64)
  else ofW64 0x7ff8000000000000#64

/-! ## The programs -/

/-- `(hn, ln)`, context `[ax, x, …]`. -/
def cnHLIR (nf : Bool) (L : L64Words) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "hn + ln = log2(1 + x), with |ln| <= 2^-53*|hn + ln|.") <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 wSmall)))
    -- h: [ax, x, …]
    (.note (.rem "|x| < 2^-25: the series of log2(1 + x). h is x times the leading word of") <|
     .note (.rem "1/ln 2, l the error of that product and the further terms.") <|
     .let_ "h" (.mul64 (v# 1) (.f64 wKh))
    -- l: [h, ax, x, …]
    (.let_ "l" (.add64 (fmsNIR nf (v# 2) (.f64 wKh) (v# 0))
        (.mul64 (v# 2) (.add64 (.f64 wKl) (.mul64 (v# 2) (.add64 (.f64 wK2) (.mul64 (v# 2) (.f64 wK3)))))))
    -- hn: [l, h, ax, x, …]
    (.let_ "hn" (.add64 (v# 1) (v# 0))
    -- [hn, l, h, …]
    (.tcons (v# 0) (.tcons (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) .tnil)))))
    -- [T, X, ax, x, …]
    (.note (.rem "\nOtherwise X + T = 1 + x, and log2(1 + x) = log2(X) + T/(X ln 2) nearly.") <|
     .unpack (names := ["X", "T"]) Mathri.Log1p.log1pTIR
    -- c: [T, X, ax, x, …]
    (.note (.rem "c = T/X, taken as 0 for huge x (from 2^1022).") <|
     .let_ "c" (.div64 (.ite (.ult (v# 2) (.word 0x7fd0000000000000#64)) (v# 0) (.f64 wZero64)) (v# 1))
    -- wX: [c, T, X, …]
    (.note (.rem "log2(X) by the kernel of pow; a subnormal X is scaled by 2^52 and the bias") <|
     .note (.rem "raised to 1076.") <|
     .let_ "wX" (.bits64 (v# 2))
    -- a: [wX, c, T, X, …]
    (.let_ "a" (.ite (.ult (v# 0) (.word wMinN)) (.f64 w1076) (.f64 w1024))
    -- x': [a, wX, c, T, X, …]
    (.let_ "xp" (.ite (.ult (v# 1) (.word wMinN)) (.mul64 (.ofBits64 (v# 1)) (.f64 w2p52)) (.ofBits64 (v# 1)))
    -- [x', a, wX, c, T, X, …]
    (.unpack (names := ["h", "l"]) (l64KerNIR nf L)
    -- hn0: [l, h, x', a, wX, c, …]
    (.note (.rem "Renormalize, add c/ln 2 to the low word, and renormalize again.") <|
     .let_ "hn0" (.add64 (v# 1) (v# 0))
    -- ln0: [hn0, l, h, x', a, wX, c, …]
    (.let_ "ln0" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- l: [ln0, hn0, l, h, x', a, wX, c, …]
    (.let_ "l" (.add64 (v# 0) (.mul64 (v# 7) (.f64 wKh)))
    -- hn: [l, ln0, hn0, …]
    (.let_ "hn" (.add64 (v# 2) (v# 0))
    -- [hn, l, ln0, hn0, …]
    (.tcons (v# 0) (.tcons (.add64 (.sub64 (v# 3) (v# 0)) (v# 1)) .tnil))))))))))))

/-- The core, context `[n, x]`. -/
def cnMagIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.u64, .f64] .u64 :=
  -- ax: [n, x]
  .note (.rem "(1 + x)^n = 2^(n*log2(1 + x)).") <|
  .let_ "ax" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  -- [ax, n, x]
  (.note (.rem "|x| < 2^-450: the result is 1 within an ulp.") <|
   .ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny))) (.word 0x3ff0000000000000#64)
  -- [x, ax, n, x], then [ax, x, ax, n, x]
  (.let_ "x" (v# 2) (.let_ "" (v# 1)
  -- [ln, hn, ax, x, ax, n, x]
  (.note (.rem "\nhn + ln = log2(1 + x) as a double-double.") <|
   .unpack (names := ["hn", "ln"]) (cnHLIR nf L)
  -- nh: [ln, hn, ax, x, ax, n, x]
  (.note (.rem "n = nh + nl: nh = (double)n, nl the rest, nonzero only for |n| >= 2^53.") <|
   .let_ "nh" (.cvt64 (v# 5))
  -- u: [nh, ln, hn, …]
  (.let_ "u" (.bits64 (v# 0))
  -- be: [u, nh, ln, hn, …]
  (.let_ "be" (.and (.shr (v# 0) 52) (.word 0x7ff#64))
  -- nl: [be, u, nh, ln, hn, ax, x, ax, n, x]
  (.let_ "nl" (.ite (.ult (.word 1075#64) (v# 0))
      (.cvt64 (.isub (v# 8)
        (.ite (.eq (.shr (v# 1) 63) (.word 1#64))
          (.isub (.word 0#64) (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64))
            (.word 0x10000000000000#64)) (.isub (v# 0) (.word 1075#64))))
          (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
            (.isub (v# 0) (.word 1075#64))))))
      (.ofBits64 (.word 0#64)))
  -- th0: [nl, be, u, nh, ln, hn, …]
  (.note (.rem "th + tl = (nh + nl)*(hn + ln), that is n*log2(1 + x).") <|
   .let_ "th0" (.mul64 (v# 3) (v# 5))
  -- c: [th0, nl, be, u, nh, ln, hn, …]
  (.let_ "c" (.mul64 (v# 1) (v# 6))
  -- th: [c, th0, nl, be, u, nh, ln, hn, …]
  (.let_ "th" (.add64 (v# 1) (v# 0))
  -- tl: [th, c, th0, nl, be, u, nh, ln, hn, …]
  (.let_ "tl" (.add64 (.add64 (pdTPIR nf (v# 6) (v# 8) (v# 2)) (.mul64 (v# 6) (v# 7)))
    (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)))
  -- [tl, th, …]
  (.note (.rem "\nOverflow for th of about 1024 or more, underflow to 0 from th = -1075 down.") <|
    .ite (.lt64 (v# 1) (.f64 w1024q))
    (.ite (.lt64 (.f64 wM1075) (v# 1))
      -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
      (.note (.rem "2^(th + tl): W is the word of the reduced power with the exponent added.") <|
       .let_ "th" (v# 1)
      (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, …]
      (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- W: [fl', sb, fl, th', th, tl, …]
      (.let_ "W" (.iadd (.bits64 (.add64 (v# 3) (v# 0))) (.shl (.shr (v# 1) 12) 52))
      -- [W, fl', sb, fl, th', th, tl, …]
      (.note (.rem "Below th = -1020 the result may be subnormal: build it 2^64 times too") <|
       .note (.rem "large and multiply by 2^-64. From th = 1022 up, build half of it and") <|
       .note (.rem "double.") <|
       .ite (.lt64 (v# 5) (.f64 wM1020))
        (.let_ "r" (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0x0400000000000000#64))) (.f64 wM64))
          -- a result below `2^-1022` raises underflow (its operations may be exact)
          (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wMinN))
            (.flag .underflow (.f64 1) (.bits64 (v# 0))) (.bits64 (v# 0))))
        (.ite (.lt64 (v# 5) (.f64 w1022)) (v# 0)
          (.bits64 (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0xfff0000000000000#64)))
            (.f64 wTwo64)))))))))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64)))))))))))))))

/-- The whole core, context `[n, x]`. -/
def cnMagWIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.u64, .f64] .u64 :=
  .and (cnMagIR nf L E) (.word 0x7fffffffffffffff#64)

/-- The call of the core on `(x, n)`, as the C function `name`. -/
def cnCallIR (nf : Bool) (name : String) (L : L64Words) (E : E64Words) {Γ : List Ty} (x : Exp Γ .f64)
    (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.f64, .u64]) (params := ["x", "n"]) name .hot (cnMagWIR nf L E)
    (.tcons x (.tcons n .tnil))

/-- `compoundn`, in the context `[n, x]`, around the core `mag`. -/
def compoundnIR (mag : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64 → Exp Γ .u64) : Exp [.u64, .f64] .f64 :=
  -- ux: [n, x]
  .note (.rem "compoundn: (1 + x)^n, with the special cases of C23 (Annex F).") <|
  .let_ "ux" (.bits64 (v# 1))
  -- [ux, n, x]
  (.note (.rem "-1 < x < +inf. x = +-0 or n = 0 gives 1.") <|
   .ite (.ult (v# 0) (.iadd (.word 0x7ff0000000000000#64) (.shl (.shr (v# 0) 63) 62)))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0#64))
      (.ofBits64 (.word 0x3ff0000000000000#64))
      (.ite (.eq (v# 1) (.word 0#64)) (.ofBits64 (.word 0x3ff0000000000000#64))
        (.ofBits64 (mag (v# 2) (v# 1)))))
    (.note (.rem "\nn = 0: 1, but NaN (invalid) for x < -1.") <|
     .ite (.eq (v# 1) (.word 0#64))
      (.ite (.ult (.isub (v# 0) (.word 0xbff0000000000001#64)) (.word 0x4000000000000000#64))
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))
        (.ofBits64 (.word 0x3ff0000000000000#64)))
      (.note (.rem "x = -1: +inf with divide-by-zero for n < 0, +0 for n > 0.") <|
       .ite (.eq (v# 0) (.word 0xbff0000000000000#64))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1))
          (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
          (.ofBits64 (.word 0#64)))
        (.note (.rem "x = +inf: +0 for n < 0, +inf for n > 0. Otherwise x < -1 or NaN: NaN") <|
         .note (.rem "(invalid unless x is NaN).") <|
         .ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
          (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1)) (.ofBits64 (.word 0#64))
            (.ofBits64 (.word 0x7ff0000000000000#64)))
          (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-! ## The programs compute the models -/

set_option maxRecDepth 100000 in
theorem cnHLIR_eval (L : L64Words) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (cnHLIR nf L (Γ := Γ)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (absW x) (.cons x ρ)) =
      ((cnHLWord nf L x).1, (cnHLWord nf L x).2, ()) := by
  unfold cnHLIR cnHLWord
  by_cases hs : (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true hs, ite_true, fmsNIR_eval]
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_false hs, Bool.false_eq_true, ite_false,
      Mathri.Log1p.log1pTIR_eval, l64KerNIR_eval]

set_option maxRecDepth 100000 in
private theorem cnMagIR_eval (L : L64Words) (E : E64Words) (x : Binary64) (n : BitVec 64) :
    (cnMagIR nf L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cnMagWord nf L E x n := by
  unfold cnMagIR cnMagWord
  by_cases ht : (absW x).toNat < (BitVec.ofNat 64 wTiny).toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true ht, ite_true]
  · have hc := cnHLIR_eval (nf := nf) L (Γ := [.u64, .u64, .f64]) x
      (.cons (absW x) (.cons n (.cons x .nil)))
    simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_false ht, Bool.false_eq_true, ite_false,
      hc, pdEKIR_eval, ite_self, pdTPIR_eval, pdMAIR_eval]
    rfl

theorem cnMagWIR_eval (L : L64Words) (E : E64Words) (x : Binary64) (n : BitVec 64) :
    (cnMagWIR nf L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cnMagW nf L E x n := by
  simp only [cnMagWIR, Exp.evalP, cnMagIR_eval]
  rfl

/-- The core's model, for the shell. -/
abbrev CnMagOK (mag : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64 → Exp Γ .u64)
    (magF : Binary64 → BitVec 64 → BitVec 64) : Prop :=
  ∀ {Γ : List Ty} (x : Exp Γ .f64) (n : Exp Γ .u64) (ρ : Env Γ),
    (mag x n).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magF (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)

theorem cnCallIR_ok (nf : Bool) (name : String) (L : L64Words) (E : E64Words) :
    CnMagOK (fun x n => cnCallIR nf name L E x n) (cnMagW nf L E) := by
  intro Γ x n ρ
  unfold cnCallIR
  rw [show ∀ (B : Exp [.u64, .f64] .u64),
      (Exp.call (ps := [.f64, .u64]) (params := ["x", "n"]) name .hot B
        (.tcons x (.tcons n .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    cnMagWIR_eval]

theorem compoundnIR_eval {mag : ∀ {Γ : List Ty}, Exp Γ .f64 → Exp Γ .u64 → Exp Γ .u64}
    {magF : Binary64 → BitVec 64 → BitVec 64} (hm : CnMagOK mag magF) (x : Binary64) (n : BitVec 64) :
    (compoundnIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      compoundnG magF x n := by
  simp only [compoundnIR, Exp.evalP, Env.get, hm]
  rfl

end Mathri.Compoundn
