/-
The programs without FMA of every rounding mode of the binary64 `log1p`, `log2p1` and `log10p1`, on
the kernel of `Mathri.Log.lnaCRFn`. With `L = log b`:

    |x| < 2^-56       the tiny arm (below)
    |x| < 2^-8        the polynomial on v = x, s = 0, t + a ~ x/L
    x > -1            u = x + 1, c = 1 + x - u, d = c/u, the kernel on u with a + d/L in place of a
    x = -1            -inf
    x < -1            NaN

From `h + l` and the width of `Mathri.Log.lnaPNFn`'s test: `cr` (NaN if undecided), the faithful
`Mathri.F64.fixDD` and the two ends, with the accurate paths of `_in` behind.

The tiny arm of `log1p` is one step below `2^200·x`, scaled back. That of `log2p1` and `log10p1` is
`x/L - x²/(2L)` as a double-double of `2^200·x`, scaled back; below `wSub`, where the result is
subnormal, `pN` takes the nearest integer of `|x|·2^1074/L` and `in` the accurate path.
-/
module

public import Mathri.Log.F64.AnyMode.NoFma.Fn
public import Mathri.Log1p.F64.AnyMode.Fn
public import Mathri.F64.ModeEnds
public import Mathri.F64.InShellM

@[expose] public section

namespace Mathri.Log1p.AnyMode.NoFma

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p Mathri.Log.LFN FloatLib.Floats

set_option maxRecDepth 20000

/-- What differs between the functions. -/
structure LPN where
  /-- base `e` -/
  e : Bool
  /-- base `2`: the powers of two of `1 + x` are exact -/
  p2 : Bool
  P : LFWords
  N : LFWordsN
  /-- the word of `|x|` below which `b`'s result is subnormal -/
  wSub : BitVec 64
  /-- `floor(2^63 / log b)` -/
  C : BitVec 64

/-- The word of `2^900`. -/
def wHuge : BitVec 64 := 0x7830000000000000#64
/-- The word of `2^54`. -/
def wExactTop : BitVec 64 := 0x4350000000000000#64
/-- The word of `2^-63`. -/
def wE63 : Nat := 0x3c00000000000000
/-- The word of `0.5`. -/
def wHalf : Nat := 0x3fe0000000000000

/-! ## The programs -/

/-- `h`, `v2` and `l` on `[a, t, s, v, …]`, bound around `body`: `[l, v2, h, a, t, s, v, …]`. -/
def tailIR (P : LFWords) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  (.let_ "v2" (.mul64 (v# 4) (v# 4))
  (.let_ "l" (.add64 (.mul64 (v# 0) (.add64
        (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 5) (.f64 P.p5)) (.f64 P.p4)))
          (.add64 (.mul64 (v# 5) (.f64 P.p3)) (.f64 P.p2))))
        (.add64 (.mul64 (v# 5) (.f64 P.p1)) (.f64 P.p0))))
      (.add64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3)) (v# 2)))
    body))

/-- The arm `|x| < 2^-8` on `[x, …]`: `[l, v2, h, a, t, s, v, a', t', x, …]` around `body`. -/
def smallIR (A : LPN) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: Γ) τ :=
  .note (.rem "\n|x| < 2^-8: the polynomial on v = x itself; t + a ~ x/ln b, t the head.") <|
  .let_ "t" (if A.e then v# 0 else .mul64 (hi27IR (v# 0)) (.f64 A.N.c0h))
  -- [t, x]
  (.let_ "a" (if A.e then .f64 0 else .add64 (.mul64 (.sub64 (v# 1) (hi27IR (v# 1))) (.f64 A.N.c0h))
      (.mul64 (v# 1) (.f64 A.N.c0l)))
  -- [a, t, x]
  (.let_ "v" (v# 2) (.let_ "s" (.f64 0) (.let_ "t'" (v# 3) (.let_ "a'" (v# 3)
    (tailIR A.P body))))))

/-- The front of the kernel on `[u, d, …]`: `[t, s, v, lo, kf, r, zh, z, iw, kk, ub, ix, u, d, …]`. -/
def frontIR (A : LPN) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: .f64 :: Γ) τ :=
  .note (.rem "u = 2^kk * z, z near 1; iw = table index; zh = the high 26 bits of z") <|
  .let_ "ix" (.bits64 (v# 0))
  (.let_ "ub" (.iadd (v# 0) (.word wAdd))
  (.let_ "kk" (.shr (v# 0) 52)
  (.let_ "iw" (.shr (v# 1) 45)
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  (.let_ "zh" (hi27IR (v# 0))
  (.let_ "r" (l64TabIR A.P.R (v# 2))
  (.note (.rem "\ns + lo = kk * log(2) - log(R[iw]), from the tables, in the result's base") <|
   .let_ "kf" (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64))) (.f64 0x4330000000000000))
  (.let_ "lo" (if A.P.wCL = 0 then l64TabIR A.P.Ll (v# 4)
    else .add64 (.mul64 (v# 0) (.f64 A.P.wCL)) (l64TabIR A.P.Ll (v# 4)))
  (.note (.rem "v = z*R[iw] - 1, small: exact by the split of z") <|
   .let_ "v" (.add64 (.add64 (.mul64 (v# 3) (v# 2)) (.f64 wMOne64)) (.mul64 (.sub64 (v# 4) (v# 3)) (v# 2)))
  (.let_ "s" (.add64 (if A.P.wCH = 0x3ff0000000000000 then v# 2 else .mul64 (v# 2) (.f64 A.P.wCH))
    (l64TabIR A.P.Lh (v# 6)))
  (.let_ "t" (if A.e then v# 1 else .mul64 (hi27IR (v# 1)) (.f64 A.N.c0h))
    body)))))))))))

/-- The arm `|x| ≥ 2^-8` after `c`, on `[c, u, one, x, …]`: the kernel on `u`. -/
def bigTailIR (A : LPN) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ :=
  .let_ "d" (.div64 (v# 0) (v# 1))
  -- [d, c, u, one, x]
  (.let_ "d'" (v# 0) (.let_ "u'" (v# 3)
  -- [u', d', d, c, u, one, x]
  (frontIR A
    -- [t, s, v, lo, kf, r, zh, z, iw, kk, ub, ix, u', d', …]
    (.let_ "a" (.add64 (if A.e then v# 3
          else .add64 (.mul64 (.sub64 (v# 2) (hi27IR (v# 2))) (.f64 A.N.c0h))
            (.add64 (.mul64 (v# 2) (.f64 A.N.c0l)) (v# 3)))
        (if A.e then v# 13 else .mul64 (v# 13) (.f64 A.P.c0h)))
      (tailIR A.P body)))))

/-- The arm `|x| ≥ 2^-8`, `x > -1`, on `[x, …]`: `[l, v2, h, a, t, s, v, …]` around `body`; `x` is
its variable `22`. `pre` sees `[c, u, one, x]`. -/
def bigIR (A : LPN) {Γ : List Ty} {τ : Ty} (pre : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ →
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) : Exp (.f64 :: Γ) τ :=
  .note (.rem "\nu + c = 1 + x, and log(u + c) = log(u) + c/u up to 2^-100; from 2^900 on, u = x and c = 0") <|
  .let_ "one" (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wHuge))
      (.f64 wOne64) (.f64 0))
  -- [one, x]
  (.let_ "u" (.add64 (v# 1) (v# 0))
  -- [u, one, x]
  (.let_ "c" (.ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
        (.word 0x3ff0000000000000#64))
      (.sub64 (v# 2) (.sub64 (v# 0) (v# 1)))
      (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))))
  -- [c, u, one, x]
  (pre (bigTailIR A body))))

/-- `x/L - x²/(2L)` of a tiny `x` as `h + l`, times `2^200`, on `[x, …]`: `[l, h, xs, x, …]`. -/
def tinyIR (A : LPN) {Γ : List Ty} {τ : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) τ) :
    Exp (.f64 :: Γ) τ :=
  .note (.rem "|x| < 2^-56: h + l ~ (x - x^2/2)/ln b, times 2^200 (no operand is subnormal)") <|
  .let_ "xs" (.mul64 (v# 0) (.f64 wLpUp))
  -- [xs, x]
  (.let_ "h" (.mul64 (hi27IR (v# 0)) (.f64 A.N.c0h))
  -- [h, xs, x]
  (.let_ "l" (.sub64 (.add64 (.mul64 (.sub64 (v# 1) (hi27IR (v# 1))) (.f64 A.N.c0h))
        (.mul64 (v# 1) (.f64 A.N.c0l)))
      (.mul64 (.mul64 (v# 1) (.mul64 (.ite (.ult (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64))
        (.word 0x3370000000000000#64)) (.f64 0) (v# 2)) (.f64 A.P.c0h))) (.f64 wHalf)))
    body))

/-- The word of the integer nearest to `|x|·2^1074/L`, with `x`'s sign. -/
def intIR (A : LPN) : Exp [.f64] .f64 :=
  .note (.rem "The result is subnormal: the word of its magnitude is the integer nearest to \
      |x|*2^1074 / log(b).") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.let_ "n" (.ite (.ult (v# 0) (.word 0x0020000000000000#64)) (v# 0)
      (.shl (.isub (v# 0) (.word 0x0010000000000000#64)) 1))
   (.ofBits64 (.or (.shr (.iadd (.umulhi (.shl (v# 0) 2) (.word A.C)) (.word 1#64)) 1)
      (.and (v# 2) (.word 0x8000000000000000#64))))))

/-- The tiny arm of `cr`. -/
def tinyCrIR (A : LPN) : Exp [.f64] .f64 :=
  if A.e then
    .note (.rem "|x| < 2^-56: log1p(x) is just below x: one step down from 2^200 x, scaled back.") <|
      .mul64 (.sub64 (.mul64 (v# 0) (.f64 wLpUp)) (.f64 0x0010000000000000)) (.f64 wLpDown)
  else
    tinyIR A
      -- [l, h, xs, x]
      (.let_ "w" (.mul64 (v# 1) (.f64 wE63))
      (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
      (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
        (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (.mul64 (v# 1) (.f64 wLpDown))
          (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- The end of `cr` on `[l, v2, h, …]`. -/
def crEndIR (A : LPN) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 := lnaTestIR A.P

/-- `cr`: rounded in the mode, or NaN. -/
def crFn (A : LPN) (name : String) : Fn1D :=
  ⟨name, .note (.rem "NaN (undecided) on x <= -1 and where the test fails.") <|
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpTiny))
      (tinyCrIR A)
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpSmall))
        (smallIR A (crEndIR A))
        (.ite (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64))
          (bigIR A id (crEndIR A))
          (.ofBits64 (.word 0x7ff8000000000000#64))))⟩

/-- The end of `pN` on `[l, v2, h, …]`. -/
def pnEndIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "h'" (v# 2) (.let_ "l'" (v# 1) fixDDIR)

/-- The tiny arm of `pN`. -/
def tinyPnIR (A : LPN) : Exp [.f64] .f64 :=
  if A.e then .note (.rem "log1p(x) is within x^2 of x, and x is faithful") (v# 0)
  else
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word A.wSub))
      (intIR A)
      (tinyIR A (.let_ "h'" (v# 1) (.let_ "l'" (v# 1) (.let_ "r" fixDDIR
        (.mul64 (v# 0) (.f64 wLpDown))))))

/-- The common program, faithful by default. The tiny arm can depend on the error budget. -/
def pnFn (A : LPN) (name : String) (tiny : Exp [.f64] .f64 := tinyPnIR A)
    (descr : String := "Faithful in the current rounding mode.") : Fn1D :=
  ⟨name, .note (.rem descr) <|
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpTiny))
      tiny
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpSmall))
        (smallIR A pnEndIR)
        (.ite (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64))
          (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
            (bigIR A id pnEndIR)
            (v# 0))
          (.ite (.eq (.bits64 (v# 0)) (.word 0xbff0000000000000#64))
            (.flag .divByZero (v# 0) (.ofBits64 (.word 0xfff0000000000000#64)))
            (.flag .invalid (v# 0) (.ofBits64 (.word 0x7ff8000000000000#64))))))⟩

/-- Both ends the word `w`. -/
def bothIR {Γ : List Ty} (v : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "v" v (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- The accurate path of `_in`, on the word of `x`. -/
abbrev SlowIR := (Γ : List Ty) → Exp (.u64 :: Γ) (.tup [.f64, .f64])

/-- The tiny test of `_in` on `[l, h, xs, x]`. -/
def tinyInTestIR (slow : SlowIR) : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "w" (.mul64 (v# 1) (.f64 wE63))
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.let_ "d" (.add64 (.sub64 (v# 4) (v# 1)) (v# 3))
    -- [d, ub, lb, w, l, h, xs, x]
    (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
          (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64)))
      (.unpack (ts := [.f64, .f64]) (names := ["lo", "hi"])
        (.let_ "c" (v# 2) (.let_ "e" (.bits64 (v# 1)) endsSIR))
        (.tcons (.mul64 (v# 1) (.f64 wLpDown)) (.tcons (.mul64 (v# 0) (.f64 wLpDown)) .tnil)))
      (.let_ "ux" (.bits64 (v# 7)) (slow _))))))

/-- The tiny arm of `_in`. -/
def tinyInIR (A : LPN) (slow : SlowIR) : Exp [.f64] (.tup [.f64, .f64]) :=
  if A.e then
    .note (.rem "|x| < 2^-56: log1p(x) < x (for x != 0) rounds to x: the ends are next(x, -inf) and x.")
      (.let_ "e" (.iadd (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
        (.word 0x8000000000000000#64)) (.let_ "x" (v# 1) (.let_ "e'" (v# 1) endsSIR)))
  else
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (bothIR (v# 0))
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word A.wSub))
        (.let_ "ux" (.bits64 (v# 0)) (slow _))
        (tinyIR A (tinyInTestIR slow)))

/-- The end of `_in` on `[l, v2, h, …]`, `x` the variable `ix` of the context of the slow path. -/
def inEndIR (A : LPN) {Γ : List Ty} (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "h'" (v# 2) (.let_ "l'" (v# 1) (.let_ "w" (lnaWidthAtIR A.P) (endsWIR slow)))

/-- The exact results of `log2p1_in` before the division, on `[c, u, one, x]`. -/
def exactIR (A : LPN) (body : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  if A.p2 then
    .note (.rem "c = 0 and u a power of two: log2(1 + x) is its exponent, exactly.") <|
      .ite (.ult (.or (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
            (.or (.and (.bits64 (v# 1)) (.word 0x000fffffffffffff#64))
              (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)) (.word wExactTop))
                (.word 0#64) (.word 1#64)))) (.word 1#64))
        (bothIR (.sub64 (.cvt64 (.shr (.bits64 (v# 1)) 52)) (.f64 0x408ff80000000000)))
        body
  else body

/-- The enclosure, off the exact results of `log10p1`. -/
def inBodyIR (A : LPN) (slow : SlowIR) : Exp [.f64] (.tup [.f64, .f64]) :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpTiny))
    (tinyInIR A slow)
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpSmall))
      (smallIR A (inEndIR A (Γ := [.f64, .f64, .f64, .f64, .f64, .f64, .f64])
        (.let_ "ux" (.bits64 (v# 15)) (slow _))))
      (.ite (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64))
        (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
          (bigIR A (exactIR A) (inEndIR A (Γ := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64,
            .u64, .u64, .u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64])
            (.let_ "ux" (.bits64 (v# 28)) (slow _))))
          (.ite (.eq (.bits64 (v# 0)) (.word 0x7ff0000000000000#64)) (bothIR (v# 0))
            (.flag .invalid (v# 0) (bothIR (.ofBits64 (.word 0x7ff8000000000000#64))))))
        (.ite (.eq (.bits64 (v# 0)) (.word 0xbff0000000000000#64))
          (.flag .divByZero (v# 0) (bothIR (.ofBits64 (.word 0xfff0000000000000#64))))
          (.flag .invalid (v# 0) (bothIR (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-- The interval version, `wrap` the exact results of `log10p1`. -/
def inFnP (A : LPN) (slow : SlowIR) (wrap : Exp [.f64] (.tup [.f64, .f64]) → Exp [.f64] (.tup [.f64, .f64]))
    (name : String) : Fn1DI :=
  ⟨name, .note (.rem "The two neighboring doubles around the logarithm of 1 + x, the lower one first. The \
      float operations may round in any mode.") <| wrap (inBodyIR A slow)⟩

end Mathri.Log1p.AnyMode.NoFma
