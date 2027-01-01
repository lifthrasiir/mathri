/-
The binary64 `asinh`, `acosh` and `atanh` of every rounding mode without FMA, as MathriIR programs. With
`th + tl` the double-double of the FMA programs of every mode (`Mathri.Asinh.asmT`, `acmT`, `atmT`), each
is `log(th + tl)`, on the kernel of the FMA-free fast path of `log_cr` (`Mathri.Log.LFN.lfCoreNIR`) in the
caller's mode: `h + l + d` with `d = n/q ~= tl/th`, and a width `w = v²·wV + |h|·2^-62` above its error.
The sign of `x` goes on `h` and `l`, so the rounding sees the sign of the result. Past `2^25`, `th = 2a`
and `d = 1/th²`. From `(h, l, w)`:

* `asnNfCRFn`, `acnNfCRFn`, `atnNfCRFn`: `h + (l - w)` if it is `h + (l + w)`, else NaN, and one step off
  `x` for the tiny arguments of the odd functions;
* `asnNfPNFn`, `acnNfPNFn`, `atnNfPNFn`: `h + l` through `Mathri.F64.fixDD`, faithful;
* `asnNfInFn`, `acnNfInFn`, `atnNfInFn`: the two ends, or the integer accurate path of `_in`.
-/
module

public import Mathri.Log.F64.CR.NoFma.Ker
public import Mathri.Log.F64.AnyMode.NoFma.Spec
public import Mathri.Asinh.F64.IN.AccIn
public import Mathri.Asinh.F64.AnyMode.AsinhFn
public import Mathri.Asinh.F64.AnyMode.AcoshFn
public import Mathri.Asinh.F64.AnyMode.AtanhFn
public import Mathri.F64.TinyStep
public import Mathri.F64.ModeEnds
public import Mathri.F64.InShellM
public import Mathri.F64.ProdM

@[expose] public section

namespace Mathri.Asinh.NF

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log.LFN Mathri.Log2 FloatLib.Floats

set_option maxRecDepth 20000

/-! ## The words -/

/-- `2^-62`, the width of the test relative to `h`. -/
def wH : Nat := 0x3c10000000000000

/-- `8·cE`, the width of the test relative to `v²`: twice that of the FMA-free `log_cr`. -/
def wV (P : LFWords) : Nat := P.cE + 0x0030000000000000

/-- `2^25`; `19/16·2^-26` and `3/2·2^-27`, below which `asinh` and `atanh` are one step off `x`. -/
def w25 : BitVec 64 := 0x4180000000000000#64
def w26i : BitVec 64 := 0x3e53000000000000#64
def w27i : BitVec 64 := 0x3e48000000000000#64
/-- `2^40`, `1 + 2^-52`, `1`, `2^1023`, `+inf`. -/
def w40 : Nat := 0x4270000000000000
def wOneUp : BitVec 64 := 0x3ff0000000000001#64
def wOneW : BitVec 64 := 0x3ff0000000000000#64
def wTop : BitVec 64 := 0x7fe0000000000000#64
def wInf : BitVec 64 := 0x7ff0000000000000#64
/-- `2^-1020`, the least `|x|` of the fast paths. -/
def wMin : BitVec 64 := 0x0030000000000000#64

/-! ## The kernel on `log(th + tl)` -/

/-- **The kernel of the FMA-free `log_cr`** (`Mathri.Log.LFN.lfCoreNIR`, base `e`) on `th`, with
`d = n/q` in the low part, on the parameters `[sx, q, n, th]`: `(h, l, w)`, halved for `atanh`. -/
def nfKerIR (P : LFWords) (half : Bool) : Exp [.u64, .f64, .f64, .f64] (.tup [.f64, .f64, .f64]) :=
  .note (.rem "h + l ~= log(th + tl) from the kernel of log, th >= 1 and n/q ~= tl/th.\n\
      th = 2^kk * z, z near 1; iw = table index; zh = the high 26 bits of z") <|
  .let_ "ix" (.bits64 (v# 3))
  -- u: [ix, sx, q, n, th]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, …]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, …]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, …]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- zh: [z, iw, kk, u, ix, …]
  (.let_ "zh" (hi27IR (v# 0))
  -- r: [zh, z, iw, kk, u, ix, …]
  (.let_ "r" (l64TabIR P.R (v# 2))
  -- kf: [r, zh, z, iw, kk, u, ix, …]
  (.note (.rem "\ns + lo = kk * log(2) - log(R[iw]), from the tables") <|
   .let_ "kf" (.sub64 (.ofBits64 (.iadd (v# 4) (.word 0x4330000000000000#64))) (.f64 0x4330000000000000))
  -- lo: [kf, r, zh, z, iw, kk, u, ix, …]
  (.let_ "lo" (if P.wCL = 0 then l64TabIR P.Ll (v# 4)
    else .add64 (.mul64 (v# 0) (.f64 P.wCL)) (l64TabIR P.Ll (v# 4)))
  -- v: [lo, kf, r, zh, z, iw, kk, u, ix, …]
  (.note (.rem "v = z*R[iw] - 1, small: exact by the split of z") <|
   .let_ "v" (.add64 (.add64 (.mul64 (v# 3) (v# 2)) (.f64 wMOne64)) (.mul64 (.sub64 (v# 4) (v# 3)) (v# 2)))
  -- s: [v, lo, kf, r, zh, z, iw, kk, u, ix, …]
  (.let_ "s" (.add64 (if P.wCH = 0x3ff0000000000000 then v# 2 else .mul64 (v# 2) (.f64 P.wCH))
    (l64TabIR P.Lh (v# 6)))
  -- a: [s, v, lo, kf, r, zh, z, iw, kk, u, ix, sx, q, n, th]
  (.note (.rem "\na: the low part of the table, and d = n/q ~= tl/th") <|
   .let_ "a" (.add64 (v# 2) (.div64 (v# 13) (v# 12)))
  -- h: [a, s, v, …]
  (.note (.rem "h + l ~= log from s (table, exponent), v, a, and the polynomial in v") <|
   .let_ "h" (.add64 (v# 1) (v# 2))
  -- v2: [h, a, s, v, …]
  (.let_ "v2" (.mul64 (v# 3) (v# 3))
  -- l: [v2, h, a, s, v, …]
  (.let_ "l" (.add64 (.mul64 (v# 0) (.add64
        (.mul64 (v# 0) (.add64 (.mul64 (v# 0) (.add64 (.mul64 (v# 4) (.f64 P.p5)) (.f64 P.p4)))
          (.add64 (.mul64 (v# 4) (.f64 P.p3)) (.f64 P.p2))))
        (.add64 (.mul64 (v# 4) (.f64 P.p1)) (.f64 P.p0))))
      (.add64 (.add64 (.sub64 (v# 3) (v# 1)) (v# 4)) (v# 2)))
  -- w: [l, v2, h, a, s, v, lo, kf, r, zh, z, iw, kk, u, ix, sx, q, n, th]
  (.note (.rem "w bounds the error of h + l") <|
   .let_ "w" (.add64 (.mul64 (v# 1) (.f64 (wV P))) (.mul64 (.ofBits64 (.and (.bits64 (v# 2))
      (.word 0x7fffffffffffffff#64))) (.f64 wH)))
  -- [w, l, v2, h, …, sx at 16]
  (.note (.rem "the sign of x: h + l and its negation are equally close to the value") <|
   .let_ "H" (.ofBits64 (.xor (.bits64 (v# 3)) (v# 16)))
  (.let_ "L" (.ofBits64 (.xor (.bits64 (v# 2)) (v# 17)))
  -- [L, H, w, …]
  (if half then
    .tcons (.mul64 (v# 1) (.f64 wHalfAt)) (.tcons (.mul64 (v# 0) (.f64 wHalfAt))
      (.tcons (.mul64 (v# 2) (.f64 wHalfAt)) .tnil))
  else .tcons (v# 1) (.tcons (v# 0) (.tcons (v# 2) .tnil))))))))))))))))))))

/-! ## The arguments -/

/-- `(tl, th) ~= a + sqrt(1 + a^2)` without FMA, for `2^-26 <= a <= 2^25`, on `[a, …]`
(`Mathri.Asinh.asinhTIR`). -/
def asnNfTIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "t = a + sqrt(1 + a^2) as a double-double th + tl; a^2 = a2h + a2l exactly (Dekker).") <|
  .let_ "a2h" (.mul64 (v# 0) (v# 0))
  -- [a2l, a2h, a, …]
  (.let_ "a2l" (peIR false (v# 1) (v# 1) (v# 0))
  -- [bg, a2l, a2h, a, …]
  (.note (.rem "sh + sl = 1 + a2h exactly: Fast2Sum, with the larger of 1 and a2h first.") <|
   .let_ "bg" (.ite (.lt64 (v# 1) (.f64 wOne64)) (.f64 wOne64) (v# 1))
  -- [sm, bg, a2l, a2h, a, …]
  (.let_ "sm" (.ite (.lt64 (v# 2) (.f64 wOne64)) (v# 2) (.f64 wOne64))
  -- [sh, sm, bg, a2l, a2h, a, …]
  (.let_ "sh" (.add64 (v# 1) (v# 0))
  -- [sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ "sl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.note (.rem "sqrt(1 + a^2) = r + rl: the square root of sh, one Newton correction from the exact\n\
      residual sh - r^2 = (sh - p) - pe, p + pe = r^2") <|
   .let_ "r" (.sqrt64 (v# 1))
  -- [p, r, sl, sh, …]
  (.let_ "p" (.mul64 (v# 0) (v# 0))
  -- [pe, p, r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ "pe" (peIR false (v# 1) (v# 1) (v# 0))
  -- [rl, pe, p, r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.let_ "rl" (.div64 (.add64 (.sub64 (.sub64 (v# 4) (v# 1)) (v# 0)) (.add64 (v# 3) (v# 7)))
      (.add64 (v# 2) (v# 2)))
  -- [th, rl, pe, p, r, sl, sh, sm, bg, a2l, a2h, a, …]
  (.note (.rem "t = th + tl by Fast2Sum, since r >= a.") <|
   .let_ "th" (.add64 (v# 3) (v# 10))
  (.tcons (.add64 (.sub64 (v# 11) (.sub64 (v# 0) (v# 4))) (v# 1)) (.tcons (v# 0) .tnil))))))))))))

/-- `(tl, th) ~= x + sqrt(x^2 - 1)` without FMA, on `[x, …]` (`Mathri.Asinh.acoshTIR`). -/
def acnNfTIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "\nth + tl ~ x + sqrt(x^2 - 1). With u = x - 1 (exact), x^2 - 1 = u^2 + 2u.") <|
  .let_ "u" (.sub64 (v# 0) (.f64 wOne64))
  -- [a2h, u, x, …]
  (.let_ "a2h" (.mul64 (v# 0) (v# 0))
  -- [a2l, a2h, u, x, …]
  (.let_ "a2l" (peIR false (v# 1) (v# 1) (v# 0))
  -- [v, a2l, a2h, u, x, …]
  (.note (.rem "Fast2Sum of u^2 and 2u, larger term first: sh + sl = a2h + 2u") <|
  .let_ "v" (.add64 (v# 2) (v# 2))
  -- [bg, v, a2l, a2h, u, x, …]
  (.let_ "bg" (.ite (.lt64 (v# 2) (v# 0)) (v# 0) (v# 2))
  -- [sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "sm" (.ite (.lt64 (v# 3) (v# 1)) (v# 3) (v# 1))
  -- [sh, sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "sh" (.add64 (v# 1) (v# 0))
  -- [sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "sl" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  -- [r, sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.note (.rem "r + rl ~ sqrt(x^2 - 1): square root and Newton correction") <|
  .let_ "r" (.sqrt64 (v# 1))
  -- [p, r, sl, sh, …]
  (.let_ "p" (.mul64 (v# 0) (v# 0))
  -- [pe, p, r, sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "pe" (peIR false (v# 1) (v# 1) (v# 0))
  -- [rl, pe, p, r, sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.let_ "rl" (.div64 (.add64 (.sub64 (.sub64 (v# 4) (v# 1)) (v# 0)) (.add64 (v# 3) (v# 8)))
      (.add64 (v# 2) (v# 2)))
  -- [th, rl, pe, p, r, sl, sh, sm, bg, v, a2l, a2h, u, x, …]
  (.note (.rem "Fast2Sum of x + r (x >= r), plus rl in the low part") <|
  .let_ "th" (.add64 (v# 12) (v# 3))
  (.tcons (.add64 (.sub64 (v# 4) (.sub64 (v# 0) (v# 13))) (v# 1)) (.tcons (v# 0) .tnil))))))))))))))

/-- `(ql, q) ~= (1 + a)/(1 - a)` without FMA, on `[a, …]` (`Mathri.Asinh.atanhTIR`). -/
def atnNfTIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "q + ql ~= (1 + a)/(1 - a) as a double-double, for 2^-27 <= a < 1.\nFirst 1 + a = nh \
      + nl exactly (Fast2Sum).") <|
  .let_ "nh" (.add64 (.f64 wOne64) (v# 0))
  -- [nl, nh, a, …]
  (.let_ "nl" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64)))
  -- [dh, nl, nh, a, …]
  (.note (.rem "1 - a = dh + dl, q = nh/dh, and ql is the division's remainder over dh:\n((1 + a) \
      - q*(1 - a))/(1 - a), with q*dh = p + pe exactly (Dekker)") <|
  .let_ "dh" (.sub64 (.f64 wOne64) (v# 2))
  -- [dl, dh, nl, nh, a, …]
  (.let_ "dl" (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 3))
  -- [q, dl, dh, nl, nh, a, …]
  (.let_ "q" (.div64 (v# 3) (v# 1))
  -- [p, q, dl, dh, nl, nh, a, …]
  (.let_ "p" (.mul64 (v# 0) (v# 2))
  -- [pe, p, q, dl, dh, nl, nh, a, …]
  (.let_ "pe" (peIR false (v# 1) (v# 3) (v# 0))
  (.tcons (.div64 (.sub64 (.add64 (.sub64 (.sub64 (v# 6) (v# 1)) (v# 0)) (v# 5))
      (.mul64 (v# 2) (v# 3))) (v# 4))
    (.tcons (v# 2) .tnil))))))))

/-- The arguments of the kernel for `asinh`, on `[ax, ux, x]`: `(th, n, q, sx)`. -/
def asnArgIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64, .u64]) :=
  .note (.rem "\nb = |x|, or 1 where the reduction does not apply (tiny, huge)") <|
  .let_ "a" (.ofBits64 (v# 0))
  -- [a, ax, ux, x]
  (.let_ "big" (.ult (.word 0x417fffffffffffff#64) (v# 1))
  -- [big, a, ax, ux, x]
  (.let_ "b" (.ite (.ult (.isub (v# 2) (.word w26i)) (.isub (.word w25) (.word w26i))) (v# 1) (.f64 wOne64))
  (.unpack (ts := [.f64, .f64]) (names := ["tl", "th"]) asnNfTIR
    -- [th, tl, b, big, a, ax, ux, x]
    (.note (.rem "past 2^25, th = 2a and tl/th = 1/th^2 (th is cut at 2^40, past which it is negligible)") <|
     .let_ "t" (.ite (v# 3) (.add64 (v# 4) (v# 4)) (v# 0))
    -- [t, th, tl, b, big, a, ax, ux, x]
    (.let_ "c" (.ite (.lt64 (v# 0) (.f64 w40)) (v# 0) (.f64 w40))
    -- [c, t, th, tl, b, big, a, ax, ux, x]
    (.tcons (v# 1) (.tcons (.ite (v# 5) (.f64 wOne64) (v# 3))
      (.tcons (.ite (v# 5) (.mul64 (v# 0) (v# 0)) (v# 1))
        (.tcons (.and (v# 8) (.word 0x8000000000000000#64)) .tnil)))))))))

/-- The arguments of the kernel for `acosh`, on `[ax, ux, x]`. -/
def acnArgIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64, .u64]) :=
  .note (.rem "\nb = x, or 2 where the reduction does not apply (x <= 1, huge)") <|
  .let_ "big" (.ult (.isub (v# 1) (.word w25)) (.word 0x3e70000000000000#64))
  -- [big, ax, ux, x]
  (.let_ "b" (.ite (.ult (.isub (v# 2) (.word wOneUp)) (.isub (.word w25) (.word wOneUp))) (v# 3)
      (.f64 0x4000000000000000))
  (.unpack (ts := [.f64, .f64]) (names := ["tl", "th"]) acnNfTIR
    -- [th, tl, b, big, ax, ux, x]
    (.note (.rem "past 2^25, th = 2x and tl/th = -1/th^2 (th is cut at 2^40)") <|
     .let_ "t" (.ite (v# 3) (.add64 (v# 6) (v# 6)) (v# 0))
    (.let_ "c" (.ite (.lt64 (v# 0) (.f64 w40)) (v# 0) (.f64 w40))
    -- [c, t, th, tl, b, big, ax, ux, x]
    (.tcons (v# 1) (.tcons (.ite (v# 5) (.f64 wMOne64) (v# 3))
      (.tcons (.ite (v# 5) (.mul64 (v# 0) (v# 0)) (v# 1))
        (.tcons (.word 0#64) .tnil))))))))

/-- The arguments of the kernel for `atanh`, on `[ax, ux, x]`. -/
def atnArgIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64, .u64]) :=
  .note (.rem "\nb = |x|, or 1/2 where the reduction does not apply (tiny, |x| >= 1)") <|
  .let_ "a" (.ofBits64 (v# 0))
  (.let_ "b" (.ite (.ult (.isub (v# 1) (.word w27i)) (.isub (.word wOneW) (.word w27i))) (v# 0)
      (.f64 0x3fe0000000000000))
  (.unpack (ts := [.f64, .f64]) (names := ["ql", "q"]) atnNfTIR
    -- [q, ql, b, a, ax, ux, x]
    (.tcons (v# 0) (.tcons (v# 1) (.tcons (v# 0)
      (.tcons (.and (v# 5) (.word 0x8000000000000000#64)) .tnil))))))

/-- `(h, l, w)` for the function with argument program `arg`, on `[ax, ux, x]`. -/
def nfHLIR (P : LFWords) (half : Bool) (name : String)
    (arg : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64, .u64])) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64, .u64]) (names := ["th", "n", "q", "sx"]) arg
    (.call (ps := [.f64, .f64, .f64, .u64]) (params := ["th", "n", "q", "sx"]) name .hot (nfKerIR P half)
      (.tcons (v# 3) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

def asnHLIR (P : LFWords) := nfHLIR P false "asinh_any_nf_kernel" asnArgIR
def acnHLIR (P : LFWords) := nfHLIR P false "acosh_any_nf_kernel" acnArgIR
def atnHLIR (P : LFWords) := nfHLIR P true "atanh_any_nf_kernel" atnArgIR

/-! ## The consumers -/

variable {Γ : List Ty}

/-- The rounding test on `[w, l, h, …]`: the result rounded in the mode, or NaN. -/
def zivWIR : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by w, more than its error. If they \
      differ, return NaN (undecided).") <|
    .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
    (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- The two ends from `(h, l, w)` on `[w, l, h, …]`; `slow` in the context `[d, ub, lb, w, l, h, …]`. -/
def endsWIR (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "lb and ub are h + l moved down and up by w, more than its error. If they are equal, no \
      double lies strictly between lb and the result, whatever the rounding mode.") <|
    .let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.note (.rem "If d, what lb lacks of h + l, exceeds w too, its sign tells on which side of lb the \
      result lies. Else the accurate path decides.") <|
    .let_ "d" (.add64 (.sub64 (v# 4) (v# 1)) (v# 3))
    (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
          (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64)))
      (.let_ "c" (v# 2) (.let_ "e" (.bits64 (v# 1)) endsSIR)) slow)))

/-- The program of `_cr`, around `hl`: below `tiny`, one step off `x` (`out`: away from zero). -/
def nfCRBody (tiny : Option (BitVec 64 × Bool)) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])) :
    Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (match tiny with
    | none => .unpack (ts := [.f64, .f64, .f64]) (names := ["h", "l", "w"]) hl zivWIR
    | some (t, out) =>
      .ite (.expect (.ult (v# 0) (.word t)) false) (subStepIR out (v# 1) (v# 2))
        (.unpack (ts := [.f64, .f64, .f64]) (names := ["h", "l", "w"]) hl zivWIR)))

/-- The faithful program around `hl`: below `tiny`, `x` itself. -/
def nfPNBody (tiny : Option (BitVec 64)) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64])) :
    Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (match tiny with
    | none => .unpack (ts := [.f64, .f64, .f64]) (names := ["h", "l", "w"]) hl
        (.let_ "h'" (v# 2) (.let_ "l'" (v# 2) fixDDIR))
    | some t =>
      .ite (.expect (.ult (v# 0) (.word t)) false) (.flag .underflow (v# 2) (v# 2))
        (.unpack (ts := [.f64, .f64, .f64]) (names := ["h", "l", "w"]) hl
          (.let_ "h'" (v# 2) (.let_ "l'" (v# 2) fixDDIR)))))

def asnNfCRFn (P : LFWords) (name : String) : Fn1D :=
  ⟨name, nfCRBody (some (w26i, false)) (asnHLIR P)⟩
/-- `x = 1` is exact, so it is not for this path; NaN for `x < 0`. -/
def acnNfCRFn (P : LFWords) (name : String) : Fn1D :=
  ⟨name, .let_ "ux" (.bits64 (v# 0))
    (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.unpack (ts := [.f64, .f64, .f64]) (names := ["h", "l", "w"]) (acnHLIR P)
      (.ite (.ult (v# 4) (.word 0x8000000000000000#64)) zivWIR (.ofBits64 (.word 0x7ff8000000000000#64)))))⟩
def atnNfCRFn (P : LFWords) (name : String) : Fn1D :=
  ⟨name, nfCRBody (some (w27i, true)) (atnHLIR P)⟩

def asnNfPNFn (P : LFWords) (name : String) : Fn1D :=
  ⟨name, nfPNBody (some w26i) (asnHLIR P)⟩
/-- Below `1` and at `-x` NaN, at `1` zero. -/
def acnNfPNFn (P : LFWords) (name : String) : Fn1D :=
  ⟨name, .let_ "ux" (.bits64 (v# 0))
    (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (.isub (v# 1) (.word wOneUp)) (.isub (.word wInf) (.word wOneUp))) true)
      (.unpack (ts := [.f64, .f64, .f64]) (names := ["h", "l", "w"]) (acnHLIR P)
        (.let_ "h'" (v# 2) (.let_ "l'" (v# 2) fixDDIR)))
      (.ite (.eq (v# 1) (.word wOneW)) (.f64 0)
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))⟩
/-- `±∞` with `divByZero` at `±1`, NaN with `invalid` beyond. -/
def atnNfPNFn (P : LFWords) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wOneW)) true)
      (nfPNBody (some w27i) (atnHLIR P))
      (.ite (.eq (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wOneW))
        (.flag .divByZero (.f64 0)
          (.ofBits64 (.xor (.word wInf) (.and (.bits64 (v# 0)) (.word 0x8000000000000000#64)))))
        (.flag .invalid (v# 0) (.ofBits64 (.word 0x7ff8000000000000#64))))⟩

/-! ## The interval versions -/

/-- `lo ≤ w < lo + n` of the word `ax`. -/
def inRangeIR (ax : Exp Γ .u64) (lo hi : BitVec 64) : Exp Γ .bool :=
  .ult (.isub ax (.word lo)) (.isub (.word hi) (.word lo))

/-- The shell: where `c` holds, the ends from `(h, l, w)`, undecided inputs to `slow`; elsewhere `rest`. -/
def shellIR (title : String) (c : Exp [.u64, .u64, .f64] .bool)
    (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64]))
    (slow : Exp [.f64, .f64, .f64, .f64, .f64, .f64, .u64, .u64, .f64] (.tup [.f64, .f64]))
    (rest : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem title) <|
    .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect c true)
      (.unpack (ts := [.f64, .f64, .f64]) (names := ["h", "l", "w"]) hl (endsWIR slow)) rest))

/-- The ends by the integer accurate path `acc` of `_in`, on the word `ux`. -/
def slowIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) {Γ : List Ty} (ux : Exp Γ .u64) :
    Exp Γ (.tup [.f64, .f64]) :=
  truncEndsIR (.let_ "ux" ux (acc _))

def asnRestIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x3e50000000000000#64))
    (.note (.rem "|x| < 2^-26: asinh x is between x and the next double toward zero (zeros: both ends are x).")
      (.let_ "x" (v# 2) (.let_ "e" (.bits64 (.neg64 (v# 3))) endsSIR)))
    (.ite (.ult (v# 0) (.word wInf)) (slowIR acc (v# 1))
      (.note (.rem "Infinities and NaN: both ends are x") <| .tcons (v# 2) (.tcons (v# 2) .tnil)))

def nan2 {Γ : List Ty} : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word (0x7ff8000000000000#64))) (.tcons (.ofBits64 (.word (0x7ff8000000000000#64))) .tnil)

/-- `top` is where the kernel's range ends. -/
def acnRestIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (top : BitVec 64 := wTop) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.eq (v# 1) (.word wOneW)) (.tcons (.f64 0) (.tcons (.f64 0) .tnil))
    (.ite (.ult (.isub (v# 1) (.word top)) (.isub (.word wInf) (.word top))) (slowIR acc (v# 1))
      (.ite (.eq (v# 1) (.word wInf)) (.tcons (v# 2) (.tcons (v# 2) .tnil))
        (.note (.rem "x < 1 or NaN: NaN") <| .flag .invalid (v# 2) nan2)))

def atnRestIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x3e40000000000000#64))
    (.note (.rem "|x| < 2^-27: atanh x is between x and the next double away from zero.")
      (.let_ "x" (v# 2) (.let_ "e" (v# 2) endsSIR)))
    (.ite (.eq (v# 0) (.word wOneW))
      (.note (.rem "|x| = 1: both ends are +-infinity") <| .flag .divByZero (.f64 0)
        (.let_ "xinf" (.ofBits64 (.xor (.word wInf) (.and (v# 1) (.word 0x8000000000000000#64))))
          (.tcons (v# 0) (.tcons (v# 0) .tnil))))
      (.ite (.ult (v# 0) (.word w27i)) (slowIR acc (v# 1))
        (.note (.rem "|x| > 1 or NaN: NaN") <| .flag .invalid (v# 2) nan2)))

set_option compiler.extract_closed false in
def asnNfInFn (P : LFWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI :=
  ⟨name, shellIR "asinh_in: the two neighboring doubles around asinh x, the lower one first. The float \
      operations may round in any mode." (inRangeIR (v# 0) w26i wTop) (asnHLIR P) (slowIR acc (v# 7))
    (asnRestIR acc)⟩

set_option compiler.extract_closed false in
def acnNfInFn (P : LFWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI :=
  ⟨name, shellIR "acosh_in: the two neighboring doubles around acosh x, the lower one first. The float \
      operations may round in any mode." (inRangeIR (v# 1) wOneUp wTop) (acnHLIR P) (slowIR acc (v# 7))
    (acnRestIR acc)⟩

set_option compiler.extract_closed false in
def atnNfInFn (P : LFWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) :
    Fn1DI :=
  ⟨name, shellIR "atanh_in: the two neighboring doubles around atanh x, the lower one first. The float \
      operations may round in any mode." (inRangeIR (v# 0) w27i wOneW) (atnHLIR P) (slowIR acc (v# 7))
    (atnRestIR acc)⟩

end Mathri.Asinh.NF
